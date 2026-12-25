// A matching engine for one stock: see SPEC.md and CHANGE.md.
//
// Orders, the id table and the price trees live in anonymous mappings outside
// the Go heap. Orders are 24 bytes, in a circular list per price. The id table
// is open addressing with a secret random hash, 8 bytes a slot. Each side is a
// B+ tree from price to the first order at that price, keyed so that the best
// price is always the greatest key. Beside each leaf are the total quantities,
// shown and hidden, of its prices and of the whole leaf, for fill or kill. What
// only icebergs have is in an array of its own, untouched if there are none.
package main

import (
	"crypto/rand"
	"encoding/binary"
	"math"
	"math/bits"
	"os"
	"runtime/debug"
	"syscall"
	"unsafe"
)

func die(what string) {
	os.Stderr.WriteString("engine: " + what + "\n")
	os.Exit(1)
}

// ---- memory outside the heap ----

const hugeMin = 8 << 20

func mapMem(size uintptr) unsafe.Pointer {
	p, _, e := syscall.Syscall6(syscall.SYS_MMAP, 0, size,
		syscall.PROT_READ|syscall.PROT_WRITE,
		syscall.MAP_PRIVATE|syscall.MAP_ANON|syscall.MAP_NORESERVE, ^uintptr(0), 0)
	if e != 0 {
		die("out of memory")
	}
	advise(p, size)
	return *(*unsafe.Pointer)(unsafe.Pointer(&p))
}

func advise(p, size uintptr) {
	if size >= hugeMin {
		syscall.Syscall(syscall.SYS_MADVISE, p, size, 14) // MADV_HUGEPAGE; only a hint
	}
}

func growMem(old unsafe.Pointer, size, to uintptr) unsafe.Pointer {
	p, _, e := syscall.Syscall6(syscall.SYS_MREMAP, uintptr(old), size, to, 1, 0, 0) // MREMAP_MAYMOVE
	if e != 0 {
		die("out of memory")
	}
	advise(p, to)
	return *(*unsafe.Pointer)(unsafe.Pointer(&p))
}

// ---- orders ----

const (
	headBit = 1 << 31 // in prev: this order is the first at its price
	iceBit  = 1 << 31 // in next: this order is an iceberg, and has an ice
)

type order struct {
	id    uint64
	price uint32
	qty   uint32 // what it shows
	next  uint32 // circular, with iceBit; for a free order, the next free one
	prev  uint32 // circular, with headBit
}

// ice is the rest of an iceberg.
type ice struct {
	hidden uint32
	show   uint32
}

const (
	orderSize = unsafe.Sizeof(order{})
	iceSize   = unsafe.Sizeof(ice{})
)

var (
	orders    unsafe.Pointer
	ices      unsafe.Pointer // by the same index
	orderCap  uint32
	orderUsed uint32 = 1 // 0 means none
	orderFree uint32
	open      uint32
)

func ord(i uint32) *order { return (*order)(unsafe.Add(orders, uintptr(i)*orderSize)) }
func iceOf(i uint32) *ice { return (*ice)(unsafe.Add(ices, uintptr(i)*iceSize)) }

func (o *order) setNext(i uint32) { o.next = i | o.next&iceBit }

// left is what order i has left, shown and hidden.
func left(i uint32) uint32 {
	o := ord(i)
	if o.next&iceBit != 0 {
		return o.qty + iceOf(i).hidden
	}
	return o.qty
}

// setLeft gives order i a new quantity, of which an iceberg hides some.
func setLeft(i, qty uint32) {
	o := ord(i)
	if o.next&iceBit != 0 {
		c := iceOf(i)
		o.qty = min(qty, c.show)
		c.hidden = qty - o.qty
		return
	}
	o.qty = qty
}

func allocOrder() uint32 {
	open++
	if i := orderFree; i != 0 {
		orderFree = ord(i).next
		return i
	}
	if orderUsed == orderCap {
		if orderCap >= headBit {
			die("too many open orders")
		}
		orders = growMem(orders, uintptr(orderCap)*orderSize, uintptr(orderCap)*2*orderSize)
		ices = growMem(ices, uintptr(orderCap)*iceSize, uintptr(orderCap)*2*iceSize)
		orderCap *= 2
	}
	i := orderUsed
	orderUsed++
	return i
}

func freeOrder(i uint32) {
	ord(i).next = orderFree
	orderFree = i
	open--
}

// ---- id table: hash in the high half of a slot, order in the low half ----

var (
	table          unsafe.Pointer
	tableCap       uint64
	tableMax       uint32 // grow when this many are open
	k0, k1, k2, k3 uint64
)

func hashID(id uint64) uint32 {
	h, l := bits.Mul64(id^k0, k1)
	h, l = bits.Mul64(h^l^k2, k3)
	return uint32(h ^ l)
}

func slotAt(i uint64) *uint64 { return (*uint64)(unsafe.Add(table, i*8)) }
func home(h uint32) uint64    { return uint64(h) * tableCap >> 32 }

// find gives the slot and the order with this id, or order 0.
func find(id uint64, h uint32) (uint64, uint32) {
	i := home(h)
	for {
		s := *slotAt(i)
		if s == 0 {
			return i, 0
		}
		if uint32(s>>32) == h && ord(uint32(s)).id == id {
			return i, uint32(s)
		}
		if i++; i == tableCap {
			i = 0
		}
	}
}

func tableInsert(h uint32, o uint32) {
	if open > tableMax {
		tableGrow()
	}
	tablePut(uint64(h)<<32 | uint64(o))
}

func tablePut(v uint64) {
	i := home(uint32(v >> 32))
	for *slotAt(i) != 0 {
		if i++; i == tableCap {
			i = 0
		}
	}
	*slotAt(i) = v
}

func setTable(n uint64) {
	table = mapMem(uintptr(n) * 8)
	tableCap = n
	tableMax = uint32(min(n/4*3, math.MaxUint32))
}

func tableGrow() {
	old, n := table, tableCap
	setTable((n + n/2 + 511) &^ 511)
	const chunk = 1 << 19 // slots; give the old table back as it is emptied
	for at := uint64(0); at < n; at += chunk {
		end := min(at+chunk, n)
		for i := at; i < end; i++ {
			if v := *(*uint64)(unsafe.Add(old, i*8)); v != 0 {
				tablePut(v)
			}
		}
		syscall.Syscall(syscall.SYS_MUNMAP, uintptr(old)+uintptr(at)*8, uintptr(end-at)*8, 0)
	}
}

// tableRemove empties slot i, moving later ones back so that no probe breaks.
func tableRemove(i uint64) {
	j := i
	for {
		if j++; j == tableCap {
			j = 0
		}
		s := *slotAt(j)
		if s == 0 {
			break
		}
		dHome := j - home(uint32(s>>32))
		if int64(dHome) < 0 {
			dHome += tableCap
		}
		dHole := j - i
		if int64(dHole) < 0 {
			dHole += tableCap
		}
		if dHome >= dHole {
			*slotAt(i) = s
			i = j
		}
	}
	*slotAt(i) = 0
}

// ---- price trees ----

const fan = 63

// node is a leaf (vals are first orders) or an inner node (vals are nodes, and
// keys are lower bounds of their keys; keys[0] is always 0). Unused keys hold
// the greatest number, which upper relies on, as it does on fan being 63.
type node struct {
	keys [fan]uint32
	vals [fan]uint32
	n    uint32
	kind uint32 // inner, or a leaf of one side; a free node has its link in vals[0]
}

const (
	leafOf = 1 // plus the side
	inner  = 3
)

const nodeSize = unsafe.Sizeof(node{})

var (
	nodes    unsafe.Pointer
	sums     unsafe.Pointer // for each leaf, the quantity at each of its prices
	leafSums unsafe.Pointer // for each leaf, the sum of those
	nodeCap  uint32
	nodeUsed uint32
	nodeFree uint32 = math.MaxUint32
)

func nd(i uint32) *node { return (*node)(unsafe.Add(nodes, uintptr(i)*nodeSize)) }

const sumsSize = unsafe.Sizeof([fan + 1]uint64{})

func (x *node) index() uintptr { return (uintptr(unsafe.Pointer(x)) - uintptr(nodes)) / nodeSize }

func (x *node) sums() *[fan + 1]uint64 {
	return (*[fan + 1]uint64)(unsafe.Add(sums, x.index()*sumsSize))
}

func leafSum(i uintptr) *uint64 { return (*uint64)(unsafe.Add(leafSums, i*8)) }

// allocNode may move every node: take pointers after it.
func allocNode() uint32 {
	if i := nodeFree; i != math.MaxUint32 {
		nodeFree = nd(i).vals[0]
		nd(i).clear(0)
		*leafSum(uintptr(i)) = 0
		return i
	}
	if nodeUsed == nodeCap {
		nodes = growMem(nodes, uintptr(nodeCap)*nodeSize, uintptr(nodeCap)*2*nodeSize)
		sums = growMem(sums, uintptr(nodeCap)*sumsSize, uintptr(nodeCap)*2*sumsSize)
		leafSums = growMem(leafSums, uintptr(nodeCap)*8, uintptr(nodeCap)*2*8)
		nodeCap *= 2
	}
	i := nodeUsed
	nodeUsed++
	nd(i).clear(0)
	return i
}

func freeNode(i uint32) {
	nd(i).vals[0] = nodeFree
	nd(i).kind = 0
	nodeFree = i
}

type tree struct {
	root   uint32
	last   uint32 // the rightmost leaf, where the best price is
	height int    // of inner nodes above the leaves
	total  uint64 // the quantity at all prices
}

var trees [2]tree // buys keyed by price, sells by ^price

// upper counts the keys at or below key, in six steps whatever they are and
// with no branch, as neither could be predicted.
func (x *node) upper(key uint32) uint32 {
	base := unsafe.Pointer(&x.keys)
	i := x.half(base, 0, key, 32)
	i = x.half(base, i, key, 16)
	i = x.half(base, i, key, 8)
	i = x.half(base, i, key, 4)
	i = x.half(base, i, key, 2)
	i = x.half(base, i, key, 1)
	return min(uint32(i), x.n) // the unused keys count when key is the greatest
}

// half gives i + step if the key at i + step - 1 is at or below key, else i.
func (x *node) half(base unsafe.Pointer, i uintptr, key uint32, step uintptr) uintptr {
	k := *(*uint32)(unsafe.Add(base, (i+step)*4-4))
	return i + step&uintptr((int64(k)-int64(key)-1)>>63)
}

// clear marks the keys from n on as unused.
func (x *node) clear(n uint32) {
	for i := n; i < fan; i++ {
		x.keys[i] = math.MaxUint32
	}
	x.n = n
}

// change adds d, which may be a negative number wrapped round, to the quantity
// at position i of leaf x.
func (t *tree) change(x *node, i uint32, d uint64) {
	x.sums()[i] += d
	*leafSum(x.index()) += d
	t.total += d
}

// insertAt puts in a key; sum is for a leaf only.
func (x *node) insertAt(i, key, val uint32, sum uint64) {
	n := x.n
	if x.kind != inner {
		s := x.sums()
		copy(s[i+1:n+1], s[i:n])
		s[i] = sum
		*leafSum(x.index()) += sum
	}
	copy(x.keys[i+1:n+1], x.keys[i:n])
	copy(x.vals[i+1:n+1], x.vals[i:n])
	x.keys[i], x.vals[i] = key, val
	x.n = n + 1
}

// removeAt takes out a key, whose quantity in a leaf must have come down to 0.
func (x *node) removeAt(i uint32) {
	n := x.n
	if i+1 < n {
		copy(x.keys[i:n-1], x.keys[i+1:n])
		copy(x.vals[i:n-1], x.vals[i+1:n])
		if x.kind != inner {
			s := x.sums()
			copy(s[i:n-1], s[i+1:n])
		}
	}
	x.keys[n-1] = math.MaxUint32
	x.n = n - 1
}

// locate gives the leaf where key belongs and the count of its keys <= key.
// The hint is any node: it is used if it is a leaf here with key in its range.
func (t *tree) locate(side, key, hint uint32) (*node, uint32) {
	x := nd(hint)
	if x.kind == leafOf+side && x.keys[0] <= key && x.n > 0 && key <= x.keys[x.n-1] {
		return x, x.upper(key)
	}
	x = nd(t.last)
	if t.height > 0 && (x.n == 0 || key < x.keys[0]) {
		x = nd(t.root)
		for h := t.height; h > 0; h-- {
			x = nd(x.vals[x.upper(key)-1])
		}
	}
	return x, x.upper(key)
}

type step struct{ node, pos uint32 }
type path [16]step

func (t *tree) descend(key uint32, p *path) {
	x := t.root
	for d := 0; d < t.height; d++ {
		i := nd(x).upper(key) - 1
		p[d] = step{x, i}
		x = nd(x).vals[i]
	}
	p[t.height] = step{x, nd(x).upper(key)}
}

func (t *tree) findLast() {
	x := t.root
	for h := t.height; h > 0; h-- {
		x = nd(x).vals[nd(x).n-1]
	}
	t.last = x
}

// insertSplit adds a key whose leaf is full.
func (t *tree) insertSplit(key, val uint32, sum uint64) {
	var p path
	t.descend(key, &p)
	for d := t.height; ; d-- {
		xi, pos := p[d].node, p[d].pos
		leaf := d == t.height
		if nd(xi).n < fan {
			nd(xi).insertAt(pos, key, val, sum)
			break
		}
		// Split at the edge when growing at an edge, so that sorted
		// prices fill their nodes.
		least := uint32(1)
		if leaf {
			least = 0
		}
		mid := uint32(fan / 2)
		if pos == fan {
			mid = fan
		} else if pos == least {
			mid = least
		}
		ri := allocNode()
		x, r := nd(xi), nd(ri)
		copy(r.keys[:], x.keys[mid:])
		copy(r.vals[:], x.vals[mid:])
		r.n = fan - mid
		r.kind = x.kind
		x.clear(mid)
		if leaf {
			copy(r.sums()[:], x.sums()[mid:fan])
			moved := uint64(0)
			for _, q := range r.sums()[:r.n] {
				moved += q
			}
			*leafSum(r.index()) = moved
			*leafSum(x.index()) -= moved
		}
		if pos > mid || mid == fan {
			r.insertAt(pos-mid, key, val, sum)
		} else {
			x.insertAt(pos, key, val, sum)
		}
		key, val = r.keys[0], ri
		if !leaf {
			r.keys[0] = 0
		}
		if d == 0 {
			top := allocNode()
			n := nd(top)
			n.keys[0], n.vals[0] = 0, xi
			n.keys[1], n.vals[1] = key, ri
			n.n = 2
			n.kind = inner
			t.root = top
			t.height++
			break
		}
		p[d-1].pos++ // the new node goes after the one it came from
	}
	t.findLast()
}

// shrink joins the thin leaf where key belongs with a neighbour, and so on up.
func (t *tree) shrink(key uint32) {
	var p path
	t.descend(key, &p)
	for d := t.height; d > 0; d-- {
		xi := p[d].node
		x := nd(xi)
		if x.n >= fan/4 {
			break
		}
		up, i := nd(p[d-1].node), p[d-1].pos
		if x.n == 0 {
			freeNode(xi)
			up.removeAt(i)
			up.keys[0] = 0
			continue
		}
		if i > 0 && nd(up.vals[i-1]).n+x.n <= fan*3/4 {
			i--
		} else if i+1 >= up.n || nd(up.vals[i+1]).n+x.n > fan*3/4 {
			break
		}
		l, ri := nd(up.vals[i]), up.vals[i+1]
		r := nd(ri)
		if d < t.height {
			r.keys[0] = up.keys[i+1]
		}
		copy(l.keys[l.n:], r.keys[:r.n])
		copy(l.vals[l.n:], r.vals[:r.n])
		if d == t.height {
			copy(l.sums()[l.n:], r.sums()[:r.n])
			*leafSum(l.index()) += *leafSum(r.index())
		}
		l.n += r.n
		freeNode(ri)
		up.removeAt(i + 1)
	}
	for t.height > 0 && nd(t.root).n == 1 {
		old := t.root
		t.root = nd(old).vals[0]
		freeNode(old)
		t.height--
	}
	t.findLast()
}

// covers says if at least need is to be had at keys from least up.
func (t *tree) covers(least uint32, need uint64) bool {
	if t.total < need {
		return false
	}
	if t.height == 0 {
		return scanLeaf(nd(t.root), least, need) == 0
	}
	return scan(nd(t.root), t.height, least, need) == 0
}

// scanLeaf gives how much of need is not met by leaf x.
func scanLeaf(x *node, least uint32, need uint64) uint64 {
	s := x.sums()
	for i := int(x.n) - 1; i >= 0 && x.keys[i] >= least; i-- {
		if s[i] >= need {
			return 0
		}
		need -= s[i]
	}
	return need
}

// scan does the same for inner node x, going into only those leaves that may
// have keys on both sides of least.
func scan(x *node, height int, least uint32, need uint64) uint64 {
	for i := int(x.n) - 1; i >= 0; i-- {
		c := x.vals[i]
		whole := x.keys[i] >= least
		switch {
		case height > 1:
			need = scan(nd(c), height-1, least, need)
		case !whole:
			need = scanLeaf(nd(c), least, need)
		default:
			q := *leafSum(uintptr(c))
			need -= min(q, need)
		}
		if need == 0 || !whole {
			break
		}
	}
	return need
}

// removeKey takes out position i of leaf x.
func (t *tree) removeKey(x *node, i uint32) {
	key := x.keys[i]
	x.removeAt(i)
	if x.n < fan/4 && x.n&3 == 0 && t.height > 0 {
		t.shrink(key)
	}
}

// ---- the book ----

// rest puts order i, with its price, quantity and iceBit set, behind the others at its price.
func rest(side, i, hint uint32) {
	o := ord(i)
	key := o.price ^ -side
	t := &trees[side]
	x, u := t.locate(side, key, hint)
	q := uint64(left(i))
	if u > 0 && x.keys[u-1] == key {
		first := x.vals[u-1]
		f := ord(first)
		tail := f.prev &^ headBit
		f.prev = i | headBit
		ord(tail).setNext(i)
		o.setNext(first)
		o.prev = tail
		t.change(x, u-1, q)
		return
	}
	o.setNext(i)
	o.prev = i | headBit
	t.total += q
	if x.n < fan {
		x.insertAt(u, key, i, q)
	} else {
		t.insertSplit(key, i, q)
	}
}

// sideOf uses that the book is never crossed: buys are all below sells.
func sideOf(price uint32) uint32 {
	x := nd(trees[0].last)
	if x.n > 0 && price <= x.keys[x.n-1] {
		return 0
	}
	return 1
}

// unlink takes order i out of the list at its price.
func unlink(side, i, hint uint32) {
	o := ord(i)
	next, prev := o.next&^iceBit, o.prev
	t := &trees[side]
	x, u := t.locate(side, o.price^-side, hint)
	t.change(x, u-1, -uint64(left(i)))
	if prev&headBit == 0 {
		ord(prev).setNext(next)
		n := ord(next)
		n.prev = prev | n.prev&headBit
		return
	}
	if next == i {
		t.removeKey(x, u-1)
		return
	}
	x.vals[u-1] = next
	ord(prev &^ headBit).setNext(next)
	ord(next).prev = prev
}

var trades, volume, value uint64

// trade matches an incoming order and gives what is left of it.
func trade(side uint32, id uint64, price, qty uint32) uint32 {
	t := &trees[side^1]
	least := price ^ -(side ^ 1)
	for {
		x := nd(t.last)
		if x.n == 0 {
			return qty
		}
		at := x.n - 1
		key := x.keys[at]
		if key < least {
			return qty
		}
		p := key ^ -(side ^ 1)
		first := x.vals[at]
		tail := ord(first).prev &^ headBit
		i := first
		before := qty
		moved := false // whether an iceberg has gone to the back
		for {
			o := ord(i)
			q := min(qty, o.qty)
			trades++
			var c uint64
			if volume, c = bits.Add64(volume, uint64(q), 0); c != 0 {
				volume = math.MaxUint64
			}
			if value, c = bits.Add64(value, uint64(q)*uint64(p), 0); c != 0 {
				value = math.MaxUint64
			}
			putTrade(id, o.id, p, q)
			qty -= q
			if o.qty != q {
				o.qty -= q
				break
			}
			next := o.next &^ iceBit
			if o.next&iceBit != 0 {
				if c := iceOf(i); c.hidden != 0 {
					o.qty = min(c.show, c.hidden)
					c.hidden -= o.qty
					if i != tail {
						ord(tail).setNext(i)
						o.prev = tail
						tail = i
						i = next
						moved = true
					}
					if qty == 0 {
						break
					}
					continue
				}
			}
			slot, _ := find(o.id, hashID(o.id))
			tableRemove(slot)
			freeOrder(i)
			if i == tail {
				i = 0
				break
			}
			i = next
			if qty == 0 {
				break
			}
		}
		t.change(x, at, -uint64(before-qty))
		if i == 0 {
			t.removeKey(x, at)
		} else if i != first || moved {
			x.vals[at] = i
			ord(tail).setNext(i)
			if i == tail {
				ord(i).prev = i | headBit
			} else {
				ord(i).prev = tail | headBit
			}
		}
		if qty == 0 {
			return 0
		}
	}
}

// ---- output ----

const outSize = 256 << 10

var (
	out  [outSize + 256]byte
	outN int
)

func flush() {
	if outN > 0 {
		if _, err := os.Stdout.Write(out[:outN]); err != nil {
			die("cannot write")
		}
		outN = 0
	}
}

var pairs [200]byte
var pow10 [20]uint64

func putNum(at int, v uint64) int {
	d := bits.Len64(v|1) * 1233 >> 12
	if d < 20 && v >= pow10[d] {
		d++
	}
	if d == 0 {
		d = 1
	}
	end := at + d
	b := out[at:end]
	i := len(b)
	for v >= 100 && i >= 2 {
		q := v / 100
		r := (v - q*100) * 2
		b[i-1] = pairs[r+1]
		b[i-2] = pairs[r]
		i -= 2
		v = q
	}
	if v >= 10 {
		b[1] = pairs[v*2+1]
		b[0] = pairs[v*2]
	} else {
		b[0] = byte('0' + v)
	}
	return end
}

func putTrade(in, resting uint64, p, q uint32) {
	n := outN
	out[n], out[n+1] = 'T', ' '
	n = putNum(n+2, in)
	out[n] = ' '
	n = putNum(n+1, resting)
	out[n] = ' '
	n = putNum(n+1, uint64(p))
	out[n] = ' '
	n = putNum(n+1, uint64(q))
	out[n] = '\n'
	if outN = n + 1; outN >= outSize {
		flush()
	}
}

func reject(id uint64, why string) {
	n := outN
	out[n], out[n+1] = 'R', ' '
	n = putNum(n+2, id)
	out[n] = ' '
	n += 1 + copy(out[n+1:], why)
	out[n] = '\n'
	if outN = n + 1; outN >= outSize {
		flush()
	}
}

func putLevel(letter byte, price uint32, count, shown, hidden uint64) {
	n := outN
	out[n], out[n+1] = letter, ' '
	n = putNum(n+2, uint64(price))
	out[n] = ' '
	n = putNum(n+1, count)
	out[n] = ' '
	n = putNum(n+1, shown)
	out[n] = ' '
	n = putNum(n+1, hidden)
	out[n] = '\n'
	if outN = n + 1; outN >= outSize {
		flush()
	}
}

// putBook prints one side from the best price. The lists of a leaf are walked
// side by side, so that their cache misses overlap.
func putBook(side uint32, xi uint32, height int) {
	x := nd(xi)
	if height > 0 {
		for i := int(x.n) - 1; i >= 0; i-- {
			putBook(side, x.vals[i], height-1)
		}
		return
	}
	var at [fan]uint32
	var live [fan]uint8
	var count, qty [fan]uint64
	n := int(x.n)
	for i := 0; i < n; i++ {
		at[i] = x.vals[i]
		live[i] = uint8(i)
	}
	for left := n; left > 0; {
		keep := 0
		for _, l := range live[:left] {
			o := ord(at[l])
			count[l]++
			qty[l] += uint64(o.qty)
			at[l] = o.next &^ iceBit
			live[keep] = l
			if at[l] != x.vals[l] {
				keep++
			}
		}
		left = keep
	}
	s := x.sums()
	for i := n - 1; i >= 0; i-- {
		putLevel("BS"[side], x.keys[i]^-side, count[i], qty[i], s[i]-qty[i])
	}
}

// ---- messages ----

type message struct {
	id    uint64
	price uint32
	qty   uint32
	show  uint32
	hash  uint32
	near  uint32 // likely the order with this id: a hint for warm
	leaf  uint32 // likely the leaf for its price: a hint for locate
	from  uint32 // likely the leaf where the order is now, the same
	kind  uint8
	side  uint8
}

const batch = 32

var (
	limit uint32
	msgs  [batch]message
	sink  uint32
)

// warm loads what a batch will need, so that cache misses overlap rather than
// queue. It changes nothing.
func warm(ms []message) {
	for i := range ms {
		m := &ms[i]
		s := *slotAt(home(m.hash))
		m.near = 0
		if uint32(s>>32) == m.hash {
			m.near = uint32(s)
		}
	}
	var a [batch * 2]uint32
	n := 0
	t := uint32(0)
	for i := range ms {
		if k := ms[i].near; k != 0 {
			o := ord(k)
			if o.next&iceBit != 0 {
				t += iceOf(k).hidden
			}
			a[n&63] = o.next &^ iceBit
			a[(n+1)&63] = o.prev &^ headBit
			n += 2
		}
	}
	for _, k := range a[:n] {
		t += ord(k).next
	}
	sink += t
	if nodeUsed > 256 {
		warmTrees(ms)
	}
}

// warmTrees does the same for the places in the trees that a batch will need,
// going down a level at a time for all of them together.
func warmTrees(ms []message) {
	type want struct {
		key, node, pos uint32
		hint           *uint32
	}
	var a [2][batch * 2]want
	var n [2]uint32
	add := func(side, price uint32, hint *uint32) {
		t := &trees[side]
		key := price ^ -side
		if key < nd(t.last).keys[0] {
			a[side][n[side]&63] = want{key: key, node: t.root, hint: hint}
			n[side]++
		}
	}
	for i := range ms {
		m := &ms[i]
		if m.kind == 4 {
			continue // it only trades, at the best price
		}
		if m.kind == 1 || m.kind == 5 {
			if m.side <= 1 {
				add(uint32(m.side), m.price, &m.leaf)
			}
		} else if m.near != 0 {
			o := ord(m.near)
			side := sideOf(o.price)
			add(side, o.price, &m.from)
			if m.kind == 3 && o.price != m.price {
				add(side, m.price, &m.leaf)
			}
		}
	}
	sum := uint32(0)
	for side := range a {
		t := &trees[side]
		ws := a[side][:n[side]]
		for h := t.height; h > 0; h-- {
			for i := range ws {
				x := nd(ws[i].node)
				ws[i].node = x.vals[x.upper(ws[i].key)-1]
			}
		}
		for i := range ws {
			x := nd(ws[i].node)
			ws[i].pos = x.upper(ws[i].key)
			*ws[i].hint = ws[i].node
		}
		for i := range ws {
			x, u := nd(ws[i].node), ws[i].pos
			ws[i].node = 0
			if u > 0 && u <= fan {
				first := x.vals[u-1]
				if x.keys[u-1] == ws[i].key {
					ws[i].node = first
				}
				s := x.sums()
				sum += first + uint32(s[u-1]) + uint32(s[(u+7)&fan]) + uint32(s[x.n&fan])
			}
		}
		for i := range ws {
			ws[i].node = ord(ws[i].node).prev &^ headBit
		}
		for i := range ws {
			sum += ord(ws[i].node).next
		}
	}
	sink += sum
}

// thin says if an iceberg would show too little of its quantity.
func thin(show, qty uint32) bool { return uint64(show)*1000 < uint64(qty) }

func handle(m *message) {
	switch m.kind {
	case 1, 4, 5:
		if m.side > 1 {
			reject(m.id, "side")
			return
		}
		if m.price == 0 || m.qty == 0 || m.kind == 5 && m.show == 0 {
			reject(m.id, "zero")
			return
		}
		if m.kind == 5 && thin(m.show, m.qty) {
			reject(m.id, "thin")
			return
		}
		if _, i := find(m.id, m.hash); i != 0 {
			reject(m.id, "duplicate")
			return
		}
		side := uint32(m.side)
		if m.kind == 4 {
			if !trees[side^1].covers(m.price^-(side^1), uint64(m.qty)) {
				reject(m.id, "unfilled")
				return
			}
		} else if open >= limit {
			reject(m.id, "busy")
			return
		}
		rem := trade(side, m.id, m.price, m.qty)
		if rem == 0 {
			return
		}
		i := allocOrder()
		o := ord(i)
		o.id, o.price, o.next = m.id, m.price, 0
		if m.kind == 5 {
			o.next = iceBit
			iceOf(i).show = m.show
		}
		setLeft(i, rem)
		tableInsert(m.hash, i)
		rest(side, i, m.leaf)
	case 2:
		slot, i := find(m.id, m.hash)
		if i == 0 {
			reject(m.id, "unknown")
			return
		}
		unlink(sideOf(ord(i).price), i, m.from)
		tableRemove(slot)
		freeOrder(i)
	case 3:
		if m.price == 0 || m.qty == 0 {
			reject(m.id, "zero")
			return
		}
		_, i := find(m.id, m.hash)
		if i == 0 {
			reject(m.id, "unknown")
			return
		}
		o := ord(i)
		isIce := o.next&iceBit != 0
		if isIce && thin(iceOf(i).show, m.qty) {
			reject(m.id, "thin")
			return
		}
		side := sideOf(o.price)
		if had := left(i); o.price == m.price && m.qty <= had {
			if m.qty == had {
				return
			}
			o.qty = min(o.qty, m.qty)
			if isIce {
				iceOf(i).hidden = m.qty - o.qty
			}
			t := &trees[side]
			x, u := t.locate(side, o.price^-side, m.from)
			t.change(x, u-1, -uint64(had-m.qty))
			return
		}
		unlink(side, i, m.from)
		rem := trade(side, m.id, m.price, m.qty)
		if rem == 0 {
			slot, _ := find(m.id, m.hash)
			tableRemove(slot)
			freeOrder(i)
			return
		}
		o.price = m.price
		setLeft(i, rem)
		rest(side, i, m.leaf)
	}
}

var in [256 << 10]byte

// run reads and handles messages until the input ends, and says how it did.
func run() string {
	pos, end := 0, 0
	eof := false
	// fill reads more, keeping what is unread. What has been answered goes
	// out first, in case whoever writes is waiting for it.
	fill := func() {
		flush()
		end = copy(in[:], in[pos:end])
		pos = 0
		n, err := os.Stdin.Read(in[end:])
		end += n
		if err != nil {
			eof = true
		}
	}
	for end < 4 {
		if eof {
			return "cut"
		}
		fill()
	}
	limit = binary.LittleEndian.Uint32(in[:])
	pos = 4
	for {
		n := 0
		stop := "" // why no more can be decoded
		for n < batch {
			b := in[pos:end]
			if len(b) == 0 {
				stop = "ok"
				break
			}
			m := &msgs[n]
			m.kind = b[0]
			switch m.kind {
			case 1, 4:
				if len(b) < 18 {
					stop = "cut"
				} else {
					m.side = b[1]
					m.id = binary.LittleEndian.Uint64(b[2:])
					m.price = binary.LittleEndian.Uint32(b[10:])
					m.qty = binary.LittleEndian.Uint32(b[14:])
					pos += 18
				}
			case 2:
				if len(b) < 9 {
					stop = "cut"
				} else {
					m.id = binary.LittleEndian.Uint64(b[1:])
					pos += 9
				}
			case 3:
				if len(b) < 17 {
					stop = "cut"
				} else {
					m.id = binary.LittleEndian.Uint64(b[1:])
					m.price = binary.LittleEndian.Uint32(b[9:])
					m.qty = binary.LittleEndian.Uint32(b[13:])
					pos += 17
				}
			case 5:
				if len(b) < 22 {
					stop = "cut"
				} else {
					m.side = b[1]
					m.id = binary.LittleEndian.Uint64(b[2:])
					m.price = binary.LittleEndian.Uint32(b[10:])
					m.qty = binary.LittleEndian.Uint32(b[14:])
					m.show = binary.LittleEndian.Uint32(b[18:])
					pos += 22
				}
			default:
				stop = "bad"
			}
			if stop != "" {
				break
			}
			m.hash = hashID(m.id)
			n++
		}
		if tableCap > 1<<15 {
			warm(msgs[:n])
		}
		for i := range msgs[:n] {
			handle(&msgs[i])
		}
		if stop == "bad" || stop != "" && eof {
			return stop
		}
		if stop != "" {
			fill()
		}
	}
}

func main() {
	debug.SetGCPercent(-1) // nothing below allocates as it goes

	for i := 0; i < 100; i++ {
		pairs[i*2], pairs[i*2+1] = byte('0'+i/10), byte('0'+i%10)
	}
	pow10[0] = 1
	for i := 1; i < 20; i++ {
		pow10[i] = pow10[i-1] * 10
	}
	var seed [32]byte
	rand.Read(seed[:])
	k0 = binary.LittleEndian.Uint64(seed[0:])
	k1 = binary.LittleEndian.Uint64(seed[8:]) | 1
	k2 = binary.LittleEndian.Uint64(seed[16:])
	k3 = binary.LittleEndian.Uint64(seed[24:]) | 1

	orderCap = 4096
	orders = mapMem(uintptr(orderCap) * orderSize)
	ices = mapMem(uintptr(orderCap) * iceSize)
	nodeCap = 64
	nodes = mapMem(uintptr(nodeCap) * nodeSize)
	sums = mapMem(uintptr(nodeCap) * sumsSize)
	leafSums = mapMem(4096)
	setTable(4096)
	for s := range trees {
		trees[s].root = allocNode()
		trees[s].last = trees[s].root
		nd(trees[s].root).kind = leafOf + uint32(s)
	}

	how := run()

	putBook(0, trees[0].root, trees[0].height)
	putBook(1, trees[1].root, trees[1].height)
	n := outN
	out[n], out[n+1] = 'E', ' '
	n = putNum(n+2, trades)
	out[n] = ' '
	n = putNum(n+1, volume)
	out[n] = ' '
	n = putNum(n+1, value)
	out[n] = ' '
	n += 1 + copy(out[n+1:], how)
	out[n] = '\n'
	outN = n + 1
	flush()
}
