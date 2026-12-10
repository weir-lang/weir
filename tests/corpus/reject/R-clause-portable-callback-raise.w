// corpus.md §5.O.2 R-clause-portable-callback-raise ❌ R-Escape: a `raise` clause calls its `portable` callback parameter after the perform site's frame has unwound
// Decision 3668 (hole, found by review during the R-Escape simplification attempt, decision 3660). R-Spawn at the perform site admits `|| -> Int { y +% 1 }` for `f: fn() -> Int portable`: it judges where the closure may run, not how long what it captures by reference lives. The clause gave a `portable` parameter no referent depending on the frame, so `f()` reached no dead node; unchecked, it reads `y` after the body unwound.
//~ ERROR R-Escape @6
//~ UNCHECKED violation borrow-liveness
effect E { raise op go(f: fn() -> Int portable) -> Unit; }
handler H for E { raise go(f: fn() -> Int portable) { f() } }
fn main() -> Int {
    with h = H { let y = 5; h.go(|| -> Int { y +% 1 }); 0 }
}
