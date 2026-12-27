// corpus.md §5.S.1 R-callback-given-through-an-op ❌ R-Spawn: a function hands its callback to an op of a capability it received, whose clause gives the callback one that writes the node the closure keeps a fact about: directly, in a closure, through a wrapper of the capability, or given itself in one; and an op whose callback's result names the region
//~ ERROR R-Spawn @29
//~ ERROR R-Spawn @31
//~ ERROR R-Spawn @33
//~ ERROR R-Spawn @35
//~ ERROR R-Spawn @38
// The function cannot see what the clause writes, and its summary says which capability gives; the caller that supplies it adds that one's writes (R-Spawn clause 26, decision 16642).
//~ UNCHECKED violation fact
struct K: forget copy { v: Int }
effect Go { tail op go() -> Unit; }
effect Mk { tail op mk(f: fn[g: Go]() -> Int) -> Int; }
effect Mr<T> { tail op mr(f: fn[g: Go]() -> T) -> Int; }
handler Set<r: region>(y: Ref[r] K) for Go shared { tail go() { let y = self.y; y.v = 99 } }
handler Fwd[m: Go] for Go shared { tail go() { m.go() } }
handler Hm<r: region>(y: Ref[r] K) for Mk shared { tail mk(f: fn[g: Go]() -> Int) { let y = self.y; with g = Set(y) { f[g]() } } }
handler Hn[m: Mk] for Mk shared { tail mk(f: fn[g: Go]() -> Int) { m.mk(f) } }
handler Hr<r: region>(y: Ref[r] K) for Mr<Ref[r] K> shared { tail mr(f: fn[g: Go]() -> Ref[r] K) { let y = self.y; with g = Set(y) { let q = f[g](); 0 } } }
fn need(x: Int) -> Int requires x < 10 { x }
fn op[m: Mk](f: fn[g: Go]() -> Int) -> Int { m.mk(f) }
fn wrapped[m: Mk](f: fn[g: Go]() -> Int) -> Int { m.mk(fn[g: Go] || -> Int { f[g]() }) }
fn given[m: Go](f: fn[g: Go]() -> Int) -> Int { with n = Fwd[m] { f[n]() } }
fn one<r: region>(y: Ref[r] K, f: fn[g: Go]() -> Int) -> Int { with m = Hm(y) { op[m](f) } }
fn two<r: region>(y: Ref[r] K, f: fn[g: Go]() -> Int) -> Int { with m = Hm(y) { wrapped[m](f) } }
fn three<r: region>(y: Ref[r] K, f: fn[g: Go]() -> Int) -> Int { with m = Hm(y) { with n = Hn[m] { op[n](f) } } }
fn four<r: region>(y: Ref[r] K, f: fn[g: Go]() -> Int) -> Int { with m = Set(y) { given[m](f) } }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, K { v: 3 });
    let n = one(y, fn[g: Go] || -> Int { let p = &*y; if p.v < 10 { g.go(); need(p.v) } else { 0 } });
    y.v = 3;
    n = n +% two(y, fn[g: Go] || -> Int { let p = &*y; if p.v < 10 { g.go(); need(p.v) } else { 0 } });
    y.v = 3;
    n = n +% three(y, fn[g: Go] || -> Int { let p = &*y; if p.v < 10 { g.go(); need(p.v) } else { 0 } });
    y.v = 3;
    n = n +% four(y, fn[g: Go] || -> Int { let p = &*y; if p.v < 10 { g.go(); need(p.v) } else { 0 } });
    y.v = 3;
    n +% with m = Hr(y) {
        m.mr(fn[g: Go] || -> Ref[a] K { let p = &*y; if p.v < 10 { g.go(); let z = need(p.v); y } else { y } }) }
}
