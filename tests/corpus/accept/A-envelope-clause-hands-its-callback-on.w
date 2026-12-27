// corpus.md §5.J A-envelope-clause-hands-its-callback-on ✅ R-Envelope: a clause hands its op's callback on to the same op of a capability its handler was given, bare and in a closure; the handler's bound then asks that capability to be `shared`, so the callback may take every edge there
//~ OUTCOME value 14
effect Go { tail op go() -> Int; }
effect Mk { tail op mk(f: fn[g: Go]() -> Int) -> Int; }
handler Three for Go shared { tail go() { 3 } }
handler Runs for Mk shared { tail mk(f: fn[g: Go]() -> Int) { with g = Three { f[g]() } } }
handler Bare[m: Mk] for Mk shared { tail mk(f: fn[g: Go]() -> Int) { m.mk(f) } }
handler Wraps[m: Mk] for Mk shared { tail mk(f: fn[g: Go]() -> Int) { m.mk(fn[g: Go] || -> Int { f[g]() +% 2 }) } }
fn main() -> Int {
    with m = Runs {
        with b = Bare[m] {
            with w = Wraps[b] { b.mk(fn[g: Go] || -> Int { g.go() +% 3 }) +% w.mk(fn[g: Go] || -> Int { g.go() +% 3 }) }
        }
    }
}
