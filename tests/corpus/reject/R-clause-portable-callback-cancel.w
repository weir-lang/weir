// corpus.md §5.O.2 R-clause-portable-callback-cancel ❌ R-Escape: R-clause-portable-callback-raise in a `once` clause after `cancel k`, and in a `linear` one after `resume k`
// Decision 3668 (hole, found by review during the R-Escape simplification attempt, decision 3660). `cancel k` and a non-tail `resume k` end the frame the continuation owns (R-HandOut clause 1), which the `portable` callback's capture of `y` lies in; unchecked, `f()` reads `y` after the body ended.
//~ ERROR R-Escape @7
//~ ERROR R-Escape @9
//~ UNCHECKED violation borrow-liveness
effect E { once op go(f: fn() -> Int portable) -> Unit; }
handler H for E { once go(f: fn() -> Int portable) cont k { cancel k; f() } }
effect L { linear op go(f: fn() -> Int portable) -> Unit; }
handler G[al: Alloc] for L { linear go(f: fn() -> Int portable) cont k { let v = resume k(()); f() +% v } }
fn main[al: Alloc]() -> Int {
    let a = with h = H { let y = 5; h.go(|| -> Int { y +% 1 }); 0 };
    let b = with g = G[al] { let z = 2; g.go(|| -> Int { z }); 0 };
    a +% b
}
