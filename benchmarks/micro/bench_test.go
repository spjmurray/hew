package perf

import (
	"context"
	"encoding/json"
	"testing"
	"unsafe"
)

// ─────────────────────────────────────────── 1. ambient context vs a parameter
//
// The design change: authorize() derives an Acl at the boundary and every
// handler takes it as a parameter. Today it is read from request context.
// context.Value is a linked-list walk, so depth is the cost.

type ctxKey int

const aclKey ctxKey = 0

type Acl struct {
	global map[string]uint8
	org    map[string]map[string]uint8
	proj   map[string]map[string]uint8
}

func buildCtx(depth int, a *Acl) context.Context {
	ctx := context.WithValue(context.Background(), aclKey, a)
	for i := 0; i < depth; i++ {
		ctx = context.WithValue(ctx, ctxKey(i+1), i)
	}
	return ctx
}

func BenchmarkACLFromContext_depth8(b *testing.B) {
	a := newAcl()
	ctx := buildCtx(8, a)
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		v := ctx.Value(aclKey).(*Acl)
		if v == nil {
			b.Fatal()
		}
	}
}

func BenchmarkACLFromContext_depth20(b *testing.B) {
	a := newAcl()
	ctx := buildCtx(20, a)
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		v := ctx.Value(aclKey).(*Acl)
		if v == nil {
			b.Fatal()
		}
	}
}

func BenchmarkACLAsParameter(b *testing.B) {
	a := newAcl()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		sink = consume(a)
	}
}

var sink bool

//go:noinline
func consume(a *Acl) bool { return a != nil }

// ───────────────────────────────────── 2. permission check: strings vs bitset
//
// With endpoints a closed enumerated set (statically known), a permission is
// a bit index and the scope walk is three ANDs. Today it is nested map lookups
// keyed by string.

func newAcl() *Acl {
	a := &Acl{
		global: map[string]uint8{},
		org:    map[string]map[string]uint8{},
		proj:   map[string]map[string]uint8{},
	}
	eps := endpoints()
	for i, e := range eps {
		if i%3 == 0 {
			a.global[e] = 0b0010
		}
	}
	a.org["org-0123456789abcdef"] = map[string]uint8{}
	a.proj["org-0123456789abcdef/proj-fedcba9876543210"] = map[string]uint8{}
	for i, e := range eps {
		if i%3 == 1 {
			a.org["org-0123456789abcdef"][e] = 0b0100
		}
		if i%3 == 2 {
			a.proj["org-0123456789abcdef/proj-fedcba9876543210"][e] = 0b0100
		}
	}
	return a
}

func endpoints() []string {
	return []string{
		"identity:organizations", "identity:projects", "identity:groups",
		"identity:users", "identity:serviceaccounts", "identity:roles",
		"identity:oauth2providers", "identity:allocations", "identity:quotas",
		"region:regions", "region:flavors", "region:images", "region:identities",
		"region:networks", "region:servers", "region:securitygroups",
		"kubernetes:clusters", "kubernetes:clustermanagers", "kubernetes:applications",
		"compute:clusters", "compute:pools", "model:project", "model:datasets",
	}
}

func (a *Acl) allowProjString(org, proj, ep string, op uint8) bool {
	if v, ok := a.global[ep]; ok && v&op != 0 {
		return true
	}
	if m, ok := a.org[org]; ok {
		if v, ok := m[ep]; ok && v&op != 0 {
			return true
		}
	}
	if m, ok := a.proj[org+"/"+proj]; ok {
		if v, ok := m[ep]; ok && v&op != 0 {
			return true
		}
	}
	return false
}

// statically-enumerated form: endpoint is an index, op is a bit
type BitAcl struct {
	global [32]uint8
	org    [32]uint8
	proj   [32]uint8
}

func (a *BitAcl) allowProjBits(ep int, op uint8) bool {
	return (a.global[ep]|a.org[ep]|a.proj[ep])&op != 0
}

func BenchmarkPermCheck_Strings(b *testing.B) {
	a := newAcl()
	eps := endpoints()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		sink = a.allowProjString("org-0123456789abcdef",
			"proj-fedcba9876543210", eps[i%len(eps)], 0b0100)
	}
}

func BenchmarkPermCheck_Bitset(b *testing.B) {
	a := &BitAcl{}
	for i := range a.org {
		a.org[i] = 0b0100
	}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		sink = a.allowProjBits(i%23, 0b0100)
	}
}

// ─────────────────────────────── 3. wire decode: reflection vs validate-in-place

type Grant struct {
	OrgID     string `json:"organizationId"`
	ProjectID string `json:"projectId"`
	GroupID   string `json:"groupId"`
	RoleID    string `json:"roleId"`
	Expiry    int64  `json:"expiry"`
	Flags     uint32 `json:"flags"`
}

var payload = []byte(`{"organizationId":"org-0123456789abcdef","projectId":"proj-fedcba9876543210","groupId":"grp-00112233445566778","roleId":"rol-8877665544332211","expiry":1789000000,"flags":6}`)

func BenchmarkDecode_JSONReflect(b *testing.B) {
	b.SetBytes(int64(len(payload)))
	for i := 0; i < b.N; i++ {
		var g Grant
		if err := json.Unmarshal(payload, &g); err != nil {
			b.Fatal(err)
		}
		sink = g.Expiry > 0
	}
}

// fixed-layout image: what a content-addressed schema permits
type GrantWire struct {
	OrgID     [20]byte
	ProjectID [21]byte
	GroupID   [19]byte
	RoleID    [20]byte
	_         [4]byte
	Expiry    int64
	Flags     uint32
	_         [4]byte
}

var wire = func() []byte {
	buf := make([]byte, unsafe.Sizeof(GrantWire{}))
	g := (*GrantWire)(unsafe.Pointer(&buf[0]))
	copy(g.OrgID[:], "org-0123456789abcdef")
	copy(g.ProjectID[:], "proj-fedcba9876543210")
	copy(g.GroupID[:], "grp-00112233445566778")
	copy(g.RoleID[:], "rol-8877665544332211")
	g.Expiry = 1789000000
	g.Flags = 6
	return buf
}()

// validate in place: check the refinements, then the bytes ARE the value
func BenchmarkDecode_ValidateInPlace(b *testing.B) {
	b.SetBytes(int64(len(wire)))
	for i := 0; i < b.N; i++ {
		if len(wire) < int(unsafe.Sizeof(GrantWire{})) {
			b.Fatal("short")
		}
		g := (*GrantWire)(unsafe.Pointer(&wire[0]))
		// the `where` clauses, as a linear scan
		if g.Expiry <= 0 || g.Flags > 0b1111 {
			b.Fatal("refinement")
		}
		sink = g.Expiry > 0
	}
}
