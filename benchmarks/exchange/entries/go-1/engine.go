// A matching engine for one stock. See SPEC.md.
//
// All state that grows lives in one reserved, lazily touched mapping, so
// nothing is ever copied to grow it and the garbage collector sees none of it:
//
//	orders  a slab of 24-byte orders, linked into a queue per price level
//	table   id -> order, open addressing, keyed hash, grown in place bit by bit
//	levels  a slab of price levels
//	nodes   two B+trees (one a side) from price to level
package main

import (
	"encoding/binary"
	"math"
	"math/bits"
	"math/rand/v2"
	"os"
	"syscall"
	"unsafe"
)

// ---------------------------------------------------------------- storage

type order struct {
	id         uint64
	qty        uint32
	next, prev uint32 // 0 is none; next also links the free list
	level      uint32
}

type level struct {
	sum   uint64
	price uint32
	side  uint32
	head  uint32 // also links the free list
	tail  uint32
	count uint32
	_     uint32
}

const (
	fan   = 31
	noKey = 1<<32 - 1
)

// node is a leaf (vals are levels) or an inner node (vals are nodes). In an
// inner node keys[i] is the least key that may be under vals[i]; keys[0] is
// always 0, as anything lower belongs there too. Keys past n are all the
// greatest number.
type node struct {
	n    uint32
	next uint32 // free list
	keys [fan]uint32
	vals [fan]uint32
}

const (
	maxOrders = 1 << 31
	maxSlots  = 1 << 31
	maxLevels = 1 << 31
	maxNodes  = 1 << 28
	hugePage  = 2 << 20
)

var (
	orders *[1 << 32]order
	table  *[1 << 33]uint64 // hash<<32 | order; 0 is empty
	levels *[1 << 32]level
	nodes  *[1 << 32]node

	capOrders, capSlots, capLevels, capNodes uint64

	topOrder, topLevel, topNode    uint32 = 1, 1, 1 // first never used
	freeOrder, freeLevel, freeNode uint32
)

func die(msg string) {
	os.Stderr.WriteString("engine: " + msg + "\n")
	os.Exit(1)
}

// reserve maps address space for everything. If the system will not give that
// much, it asks for less.
func reserve() {
	for scale := uint(0); scale < 16; scale++ {
		round := func(x uint64) uint64 { return (x + 2*hugePage - 1) &^ (hugePage - 1) }
		capOrders, capSlots = maxOrders>>scale, maxSlots>>scale
		capLevels, capNodes = maxLevels>>scale, maxNodes>>scale
		a := round(capOrders * uint64(unsafe.Sizeof(order{})))
		b := round(capSlots*8 + 1<<20)
		c := round(capLevels * uint64(unsafe.Sizeof(level{})))
		d := round(capNodes * uint64(unsafe.Sizeof(node{})))
		p, _, errno := syscall.Syscall6(syscall.SYS_MMAP, 0, uintptr(a+b+c+d+hugePage),
			syscall.PROT_READ|syscall.PROT_WRITE,
			syscall.MAP_PRIVATE|syscall.MAP_ANON|syscall.MAP_NORESERVE, ^uintptr(0), 0)
		if errno != 0 {
			continue
		}
		p = (p + hugePage - 1) &^ (hugePage - 1)
		at := func(off, size uint64) unsafe.Pointer {
			q := p + uintptr(off)
			// The first part of each region stays in small pages, so that
			// a small book is small.
			const skip = 2 * hugePage
			if size > skip {
				syscall.Syscall(syscall.SYS_MADVISE, q+skip, uintptr(size-skip), syscall.MADV_HUGEPAGE)
			}
			return *(*unsafe.Pointer)(unsafe.Pointer(&q))
		}
		orders = (*[1 << 32]order)(at(0, a))
		table = (*[1 << 33]uint64)(at(a, b))
		levels = (*[1 << 32]level)(at(a+b, c))
		nodes = (*[1 << 32]node)(at(a+b+c, d))
		return
	}
	die("out of address space")
}

func newOrder() uint32 {
	if i := freeOrder; i != 0 {
		freeOrder = orders[i].next
		return i
	}
	i := topOrder
	if uint64(i) >= capOrders {
		die("out of memory")
	}
	topOrder++
	return i
}

func dropOrder(i uint32) {
	orders[i].next = freeOrder
	freeOrder = i
}

func newLevel() uint32 {
	if i := freeLevel; i != 0 {
		freeLevel = levels[i].head
		return i
	}
	i := topLevel
	if uint64(i) >= capLevels {
		die("out of memory")
	}
	topLevel++
	return i
}

func newNode() uint32 {
	if i := freeNode; i != 0 {
		freeNode = nodes[i].next
		clearNode(i)
		return i
	}
	i := topNode
	if uint64(i) >= capNodes {
		die("out of memory")
	}
	topNode++
	clearNode(i)
	return i
}

func clearNode(i uint32) {
	nd := &nodes[i]
	nd.n = 0
	for j := range nd.keys {
		nd.keys[j] = noKey
	}
}

func dropNode(i uint32) {
	nodes[i].next = freeNode
	freeNode = i
}

// ------------------------------------------------------------- id -> order
//
// An entry's home is the top bits of its hash, so doubling the table sends
// home h to 2h or 2h+1. That lets it double in place, from the top down, a few
// slots with each insert: homes below growing/2 are still where the old, half
// sized table had them, and the rest have moved.

const firstBits = 12

var (
	key0, key1, key2 = rand.Uint64(), rand.Uint64() | 1, rand.Uint64() | 1

	shift   uint32 = 32 - firstBits
	growing uint32 // twice the first old home that has moved; 0 when all have
	open    uint32
	fullAt  uint32 = limitFor(firstBits)
	scratch []uint64
)

func limitFor(bits uint32) uint32 { return uint32((uint64(1) << bits) / 16 * 11) }

func hashID(id uint64) uint32 {
	hi, lo := bits.Mul64(id^key0, key1)
	hi, lo = bits.Mul64(hi^lo^key0, key2)
	return uint32((hi ^ lo) >> 32)
}

func home(h uint32) uint32 {
	p := h >> (shift & 31)
	if p < growing {
		p >>= 1
	}
	return p
}

func find(id uint64, h uint32) uint32 {
	for p := uint64(home(h)); ; p++ {
		e := table[p]
		if e == 0 {
			return 0
		}
		if uint32(e>>32) == h {
			if i := uint32(e); orders[i].id == id {
				return i
			}
		}
	}
}

func place(e uint64) {
	p := uint64(home(uint32(e >> 32)))
	for table[p] != 0 {
		p++
	}
	table[p] = e
}

func insert(h, i uint32) {
	if growing != 0 {
		moveSome()
	} else if open >= fullAt {
		if uint64(2)<<(32-shift) > capSlots {
			die("out of memory")
		}
		growing = 2 << (32 - shift)
		shift--
		fullAt = limitFor(32 - shift)
		moveSome()
	}
	open++
	place(uint64(h)<<32 | uint64(i))
}

// moveSome moves the top few slots of what is left of the old table.
func moveSome() {
	from := uint64(growing / 2)
	to := uint64(0)
	if from > 4096 {
		to = from - 16
		// Stop just after an empty slot, so nothing homed lower is moved.
		for to > 0 && table[to-1] != 0 {
			to--
		}
	}
	buf := scratch[:0]
	for p := to; p < from || table[p] != 0; p++ {
		if table[p] != 0 {
			buf = append(buf, table[p])
			table[p] = 0
		}
	}
	growing = uint32(2 * to)
	for _, e := range buf {
		place(e)
	}
	scratch = buf
}

func remove(h, i uint32) {
	open--
	e := uint64(h)<<32 | uint64(i)
	p := uint64(home(h))
	for table[p] != e {
		p++
	}
	hole := p
	for {
		p++
		e = table[p]
		if e == 0 {
			break
		}
		if uint64(home(uint32(e>>32))) <= hole {
			table[hole] = e
			hole = p
		}
	}
	table[hole] = 0
}

// ---------------------------------------------------------- price -> level
//
// Keys are prices for buys and inverted prices for sells, so on both sides the
// best key is the greatest: the last in the rightmost leaf.

type tree struct {
	root, right uint32
	height      int // inner nodes above a leaf
}

var books [2]tree

func flip(side uint32) uint32 { return -side } // xor with a price to get a key

// slot is the last i with keys[i] <= k, or 0 if there is none. It has no
// branches, as they could not be predicted: it compares with every eighth key,
// then with the seven in between.
func (nd *node) slot(k uint32) uint32 {
	past := int64(k) + 1
	c := 8 * (below(nd.keys[7], past) + below(nd.keys[15], past) + below(nd.keys[23], past))
	g := (*[7]uint32)(unsafe.Pointer(&nd.keys[c&24]))
	c += below(g[0], past) + below(g[1], past) + below(g[2], past) + below(g[3], past) +
		below(g[4], past) + below(g[5], past) + below(g[6], past)
	// Unused keys can only count when k is as big as they are.
	c = min(c, nd.n)
	return max(c, 1) - 1
}

// below is 1 if key < past, else 0.
func below(key uint32, past int64) uint32 { return uint32(uint64(int64(key)-past) >> 63) }

func (nd *node) insertAt(pos, k, v uint32) {
	n := nd.n
	copy(nd.keys[pos+1:n+1], nd.keys[pos:n])
	copy(nd.vals[pos+1:n+1], nd.vals[pos:n])
	nd.keys[pos], nd.vals[pos] = k, v
	nd.n = n + 1
}

func (nd *node) removeAt(pos uint32) {
	n := nd.n
	copy(nd.keys[pos:n-1], nd.keys[pos+1:n])
	copy(nd.vals[pos:n-1], nd.vals[pos+1:n])
	nd.keys[n-1] = noKey
	nd.n = n - 1
}

const maxHeight = 32

func (t *tree) findRight() {
	i := t.root
	for h := t.height; h > 0; h-- {
		i = nodes[i].vals[nodes[i].n-1]
	}
	t.right = i
}

// level gives the level for a price, making it if need be.
func (t *tree) level(price, side uint32) uint32 {
	k := price ^ flip(side)
	var path, at [maxHeight]uint32
	first, last := true, true
	known := false // whether path is filled in
	i := t.right
	if nd := &nodes[i]; nd.n == 0 || k < nd.keys[0] || nd.n == fan {
		known = true
		i = t.root
		for h := t.height; h > 0; h-- {
			nd := &nodes[i]
			s := nd.slot(k)
			path[h], at[h] = i, s
			first = first && s == 0
			last = last && s == nd.n-1
			i = nd.vals[s]
		}
	}
	nd := &nodes[i]
	pos := uint32(0)
	if nd.n > 0 {
		pos = nd.slot(k)
		if nd.keys[pos] == k {
			return nd.vals[pos]
		}
		if nd.keys[pos] < k {
			pos++
		}
	}
	lv := newLevel()
	levels[lv] = level{price: price, side: side}
	if nd.n < fan {
		nd.insertAt(pos, k, lv)
		return lv
	}
	if !known {
		die("internal error")
	}
	// Split upwards until there is room.
	v := lv
	for h := 0; ; h++ {
		nd := &nodes[i]
		if nd.n < fan {
			nd.insertAt(pos, k, v)
			break
		}
		// Prices that run steadily one way leave full nodes behind them.
		cut := uint32((fan + 1) / 2)
		if last && pos == fan {
			cut = fan
		} else if first && (pos == 0 || h > 0 && pos == 1) {
			cut = pos + 1
		}
		var keys, vals [fan + 1]uint32
		copy(keys[:], nd.keys[:pos])
		copy(vals[:], nd.vals[:pos])
		keys[pos], vals[pos] = k, v
		copy(keys[pos+1:], nd.keys[pos:])
		copy(vals[pos+1:], nd.vals[pos:])
		r := newNode()
		rn := &nodes[r]
		nd.n = uint32(copy(nd.keys[:], keys[:cut]))
		copy(nd.vals[:], vals[:cut])
		rn.n = uint32(copy(rn.keys[:], keys[cut:]))
		copy(rn.vals[:], vals[cut:])
		for j := cut; j < fan; j++ {
			nd.keys[j] = noKey
		}
		if h > 0 {
			rn.keys[0] = 0
		}
		k, v = keys[cut], r
		if h == t.height {
			top := newNode()
			tn := &nodes[top]
			tn.n = 2
			tn.keys[0], tn.vals[0] = 0, i
			tn.keys[1], tn.vals[1] = k, v
			t.root = top
			t.height++
			break
		}
		i = path[h+1]
		pos = at[h+1] + 1
	}
	t.findRight()
	return lv
}

// drop takes an empty level out.
func (t *tree) drop(lv uint32) {
	l := &levels[lv]
	k := l.price ^ flip(l.side)
	l.head = freeLevel
	freeLevel = lv
	if nd := &nodes[t.right]; nd.n > 1 && k >= nd.keys[0] {
		nd.removeAt(nd.slot(k))
		return
	}
	var path, at [maxHeight]uint32
	i := t.root
	for h := t.height; h > 0; h-- {
		nd := &nodes[i]
		s := nd.slot(k)
		path[h], at[h] = i, s
		i = nd.vals[s]
	}
	nd := &nodes[i]
	nd.removeAt(nd.slot(k))
	if nd.n > 0 || t.height == 0 {
		return
	}
	for h := 1; ; h++ {
		dropNode(i)
		i = path[h]
		nodes[i].removeAt(at[h])
		nodes[i].keys[0] = 0
		if nodes[i].n > 0 {
			break
		}
	}
	for t.height > 0 && nodes[t.root].n == 1 {
		old := t.root
		t.root = nodes[old].vals[0]
		t.height--
		dropNode(old)
	}
	t.findRight()
}

func (t *tree) print(i uint32, h int, tag byte) {
	nd := &nodes[i]
	for j := int(nd.n) - 1; j >= 0; j-- {
		if h > 0 {
			t.print(nd.vals[j], h-1, tag)
			continue
		}
		l := &levels[nd.vals[j]]
		room()
		out[outn] = tag
		outn++
		putNum(uint64(l.price))
		putNum(uint64(l.count))
		putNum(l.sum)
		putEnd()
	}
}

// ------------------------------------------------------------------ output

const (
	outSize = 1 << 16
	maxLine = 128
)

var (
	out    [outSize + maxLine]byte
	outn   uint
	digits [200]byte
)

func flush() {
	if outn > 0 {
		if _, err := os.Stdout.Write(out[:outn]); err != nil {
			os.Exit(1)
		}
		outn = 0
	}
}

func room() {
	if outn >= outSize {
		flush()
	}
}

func width(v uint64) uint {
	// log10 from log2, then put right.
	t := uint(bits.Len64(v|1)) * 1233 >> 12
	if v >= powers[t&31] {
		t++
	}
	return t
}

var powers [32]uint64

func init() {
	for i := range 100 {
		digits[2*i], digits[2*i+1] = byte('0'+i/10), byte('0'+i%10)
	}
	p := uint64(1)
	for i := range powers {
		powers[i] = math.MaxUint64
		if i < 20 {
			powers[i] = p
			p *= 10
		}
	}
	powers[0] = 0 // so that 0 has one digit
}

// putNum writes a space and a number.
func putNum(v uint64) {
	w := width(v)
	out[outn] = ' '
	end := outn + 1 + w
	outn = end
	for v >= 100 {
		q := v / 100
		r := v - q*100
		v = q
		end -= 2
		*(*[2]byte)(out[end:]) = *(*[2]byte)(digits[2*r:])
	}
	if v >= 10 {
		*(*[2]byte)(out[end-2:]) = *(*[2]byte)(digits[2*v:])
	} else {
		out[end-1] = byte('0' + v)
	}
}

func putEnd() {
	out[outn] = '\n'
	outn++
}

func putWord(s string) {
	outn += uint(copy(out[outn:], s))
}

func reject(id uint64, why string) {
	room()
	out[outn] = 'R'
	outn++
	putNum(id)
	putWord(why)
}

// ---------------------------------------------------------------- matching

var (
	limit                 uint32
	trades, volume, value uint64
)

func satAdd(a, b uint64) uint64 {
	s, c := bits.Add64(a, b, 0)
	return s | -c
}

// trade fills an incoming order as far as it will go and gives what is left.
func trade(id uint64, side, price, qty uint32) uint32 {
	other := side ^ 1
	t := &books[other]
	want := price ^ flip(other)
	var prefix [24]byte
	plen := uint(0)
	for {
		nd := &nodes[t.right]
		if nd.n == 0 {
			return qty
		}
		if nd.keys[(nd.n-1)] < want {
			return qty
		}
		lv := nd.vals[(nd.n - 1)]
		l := &levels[lv]
		at := l.price
		i := l.head
		for {
			o := &orders[i]
			q := min(qty, o.qty)

			room()
			start := outn
			if plen == 0 {
				out[outn] = 'T'
				outn++
				putNum(id)
				plen = outn - start
				prefix = *(*[24]byte)(out[start:])
			} else {
				*(*[24]byte)(out[start:]) = prefix
				outn = start + plen
			}
			putNum(o.id)
			putNum(uint64(at))
			putNum(uint64(q))
			putEnd()

			trades++
			volume = satAdd(volume, uint64(q))
			value = satAdd(value, uint64(q)*uint64(at))
			l.sum -= uint64(q)
			qty -= q
			if q < o.qty {
				o.qty -= q
				l.head = i
				orders[i].prev = 0
				return 0
			}
			next := o.next
			l.count--
			remove(hashID(o.id), i)
			dropOrder(i)
			i = next
			if i == 0 {
				t.drop(lv)
				break
			}
			if qty == 0 {
				l.head = i
				orders[i].prev = 0
				return 0
			}
		}
		if qty == 0 {
			return 0
		}
	}
}

// rest puts order i, its id already set, at the back of the queue at a price.
func rest(i, side, price, qty uint32) {
	lv := books[side].level(price, side)
	l := &levels[lv]
	o := &orders[i]
	o.qty = qty
	o.level = lv
	o.next = 0
	o.prev = l.tail
	if l.tail != 0 {
		orders[l.tail].next = i
	} else {
		l.head = i
	}
	l.tail = i
	l.count++
	l.sum += uint64(qty)
}

func unlink(i uint32) {
	o := &orders[i]
	l := &levels[o.level]
	l.count--
	l.sum -= uint64(o.qty)
	if l.count == 0 {
		books[l.side&1].drop(o.level)
		return
	}
	if o.prev != 0 {
		orders[o.prev].next = o.next
	} else {
		l.head = o.next
	}
	if o.next != 0 {
		orders[o.next].prev = o.prev
	} else {
		l.tail = o.prev
	}
}

type message struct {
	id         uint64
	price, qty uint32
	hash       uint32
	kind, side uint8
}

func (m *message) run() {
	switch m.kind {
	case 1:
		if m.side > 1 {
			reject(m.id, " side\n")
			return
		}
		if m.price == 0 || m.qty == 0 {
			reject(m.id, " zero\n")
			return
		}
		if find(m.id, m.hash) != 0 {
			reject(m.id, " duplicate\n")
			return
		}
		if open >= limit {
			reject(m.id, " busy\n")
			return
		}
		side := uint32(m.side)
		if left := trade(m.id, side, m.price, m.qty); left != 0 {
			i := newOrder()
			orders[i].id = m.id
			insert(m.hash, i)
			rest(i, side, m.price, left)
		}
	case 2:
		i := find(m.id, m.hash)
		if i == 0 {
			reject(m.id, " unknown\n")
			return
		}
		unlink(i)
		remove(m.hash, i)
		dropOrder(i)
	case 3:
		if m.price == 0 || m.qty == 0 {
			reject(m.id, " zero\n")
			return
		}
		i := find(m.id, m.hash)
		if i == 0 {
			reject(m.id, " unknown\n")
			return
		}
		o := &orders[i]
		l := &levels[o.level]
		if l.price == m.price && m.qty <= o.qty {
			l.sum -= uint64(o.qty - m.qty)
			o.qty = m.qty
			return
		}
		side := l.side & 1
		unlink(i)
		if left := trade(m.id, side, m.price, m.qty); left != 0 {
			rest(i, side, m.price, left)
		} else {
			remove(m.hash, i)
			dropOrder(i)
		}
	}
}

// ------------------------------------------------------------------- input

const batch = 32

var (
	in   [1 << 17]byte
	msgs [batch]message
	sink uint64
)

// warm touches what a batch of messages will need. The loads do not wait for
// each other, so the cache misses overlap instead of coming one by one.
func warm(ms []message) {
	var s uint64
	for i := range ms {
		s += table[home(ms[i].hash)]
	}
	var found [batch]uint32
	n := 0
	for i := range ms {
		h := ms[i].hash
		for p := uint64(home(h)); ; p++ {
			e := table[p]
			if e == 0 {
				break
			}
			if uint32(e>>32) == h {
				found[n%batch] = uint32(e)
				n++
				break
			}
		}
	}
	hits := found[:n]
	for _, i := range hits {
		s += uint64(orders[i].qty)
	}
	for _, i := range hits {
		o := &orders[i]
		s += uint64(orders[o.prev].next) + uint64(orders[o.next].prev) + uint64(levels[o.level].count)
	}
	if books[0].height >= 2 || books[1].height >= 2 {
		s += warmTrees(ms, hits)
	}
	sink += s
}

// warmTrees walks the trees for a whole batch at once, a layer at a time.
func warmTrees(ms []message, hits []uint32) uint64 {
	var keys, at [2][2 * batch]uint32
	var n [2]int
	add := func(side, price uint32) {
		k := price ^ flip(side)
		t := &books[side&1]
		if t.height < 2 || k >= nodes[t.right].keys[0] {
			return
		}
		j := n[side&1]
		keys[side&1][j], at[side&1][j] = k, t.root
		n[side&1] = j + 1
	}
	for i := range ms {
		if m := &ms[i]; m.kind == 1 && m.side < 2 {
			add(uint32(m.side), m.price)
		}
	}
	for _, i := range hits {
		// A lone order takes its level with it when it goes.
		if l := &levels[orders[i].level]; l.count == 1 {
			add(l.side, l.price)
		}
	}
	var s uint64
	for side := range books {
		keys, at := keys[side][:n[side]], at[side][:n[side]]
		for h := books[side].height; h > 0; h-- {
			for j, k := range keys {
				nd := &nodes[at[j]]
				c := nd.vals[nd.slot(k)]
				at[j] = c
				nd = &nodes[c]
				s += uint64(nd.n) + uint64(nd.keys[15]) + uint64(nd.vals[3]) + uint64(nd.vals[20])
			}
		}
	}
	return s
}

func runAll(ms []message) {
	if shift < 32-14 {
		warm(ms)
	}
	for i := range ms {
		ms[i].run()
	}
}

func main() {
	reserve()
	for s := range books {
		r := newNode()
		books[s].root, books[s].right = r, r
	}
	finish(serve())
}

func serve() string {
	r, w := 0, 0 // in[r:w] is unread
	eof := false
	header := false
	for {
		// Whatever has happened is sent before waiting for more.
		flush()
		w = copy(in[:], in[r:w])
		r = 0
		for {
			n, err := os.Stdin.Read(in[w:])
			w += n
			if err != nil {
				eof = true
			}
			if n > 0 || err != nil {
				break
			}
		}
		if !header {
			if w < 4 {
				if eof {
					return "cut"
				}
				continue
			}
			limit = binary.LittleEndian.Uint32(in[:])
			header = true
			r = 4
		}
		n := 0
		for r < w {
			k := in[r]
			size := 18
			switch k {
			case 1:
			case 2:
				size = 9
			case 3:
				size = 17
			default:
				runAll(msgs[:n])
				return "bad"
			}
			if w-r < size {
				break
			}
			b := in[r : r+size]
			r += size
			m := &msgs[n]
			m.kind = k
			if k == 1 {
				m.side = b[1]
				b = b[1:]
			}
			m.id = binary.LittleEndian.Uint64(b[1:])
			m.hash = hashID(m.id)
			if k != 2 {
				m.price = binary.LittleEndian.Uint32(b[9:])
				m.qty = binary.LittleEndian.Uint32(b[13:])
			}
			n++
			if n == batch {
				runAll(msgs[:])
				n = 0
			}
		}
		runAll(msgs[:n])
		if eof {
			if r < w {
				return "cut"
			}
			return "ok"
		}
	}
}

func finish(end string) {
	books[0].print(books[0].root, books[0].height, 'B')
	books[1].print(books[1].root, books[1].height, 'S')
	room()
	out[outn] = 'E'
	outn++
	putNum(trades)
	putNum(volume)
	putNum(value)
	putWord(" " + end + "\n")
	flush()
}
