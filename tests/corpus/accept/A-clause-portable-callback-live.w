// corpus.md §5.O.2 A-clause-portable-callback-live ✅ R-clause-portable-callback-raise's neighbour: a `tail` clause, and a `once` clause before its tail `resume`, call the capturing `portable` callback while the perform site's frame is alive
// Decision 3668. The frame is the live perform site for `tail` and the continuation's until `resume` (R-HandOut clause 1), so `f()` reads `y` and `z` while they are in scope (the `once` clause cancels `k` if the callback aborts, R-Envelope). Value 10.
//~ OUTCOME value 10
effect E { tail op go(f: fn() -> Int portable) -> Int; }
handler H for E { tail go(f: fn() -> Int portable) { f() } }
effect O { once op go(f: fn() -> Int portable) -> Int; }
handler P for O { once go(f: fn() -> Int portable) cont k { let v = f() on_abort { cancel k }; resume k(v) } }
fn main() -> Int {
    let a = with h = H { let y = 5; h.go(|| -> Int { y +% 1 }) };
    let b = with p = P { let z = 3; p.go(|| -> Int { z +% 1 }) };
    a +% b
}
