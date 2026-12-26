// corpus.md §5.J A-noreentry-shared-receiver ✅ R-NoReentry clause 1: a closure handed to a `tail` or `fallible` op enters the `shared` instance it was performed on, directly, through a function, a callback, a closure's own parameter or a clause that hands it on, and may suspend on it or abort to it (decision 16515)
// The clause runs it at the perform site, where the instance still handles its ops, and its receiver admits another entry. `twice` and `Fwd` declare no `shared`: they infer it.
//~ OUTCOME value 101
// --- shared setup ---
effect E {
    tail op go(f: fn() -> Int) -> Int;
    fallible op fg(f: fn() -> Int) -> Int;
    tail op n() -> Int;
    once op w() -> Int;
    raise op r() -> !;
}
handler H(a: Atomic[Int]) for E shared {
    tail go(f: fn() -> Int) { let x = fetch_add<Int>(&self.a, 1, Relaxed); f() }
    fallible fg(f: fn() -> Int) { let v = f(); if v == 4 { abort(9) } else { v } }
    tail n() { atomic_load<Int>(&self.a, Relaxed) }
    once w() cont k { resume k(3) }
    raise r() { 70 }
}
fn twice[c: E]() -> Int { c.go(|| -> Int { c.go(|| -> Int { c.n() }) }) }
fn hand[c: E shared](g: fn() -> Int) -> Int { c.go(g) }
fn give[c: E shared](g: fn[d: E shared]() -> Int) -> Int { g[c]() }
effect F { tail op f(g: fn() -> Int) -> Int; }
handler Fwd[c: E] for F { tail f(g: fn() -> Int) { c.go(g) } }
fn aborts() -> Int { with e = H(atomic<Int>(0)) { e.go(|| -> Int { e.r() }) } }
fn main() -> Int {
    with e = H(atomic<Int>(0)) {
        let v1 = twice[e]();
        let v2 = hand[e](|| -> Int { e.n() });
        let v3 = give[e](fn[d: E shared] || -> Int { d.go(|| -> Int { e.n() }) });
        let v4 = with x = Fwd[e] { x.f(|| -> Int { e.n() }) };
        let v5 = e.go(|| -> Int { e.w() });
        let v6 = e.fg(|| -> Int { e.go(|| -> Int { e.n() }) });
        v1 +% v2 +% v3 +% v4 +% v5 +% v6 +% e.n() +% aborts()
    }
}
