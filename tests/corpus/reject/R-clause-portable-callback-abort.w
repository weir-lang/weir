// corpus.md §5.O.2 R-clause-portable-callback-abort ❌ R-HandOut, W-FnValue: a `fallible` clause aborts with its `portable` callback parameter, which becomes the `with`'s value
// Decision 3668 (hole, found by review during the R-Escape simplification attempt, decision 3660). The `abort` value outlives the perform site's frame, whose `y` the callback captures by reference (R-HandOut clause 2); with no referent for a `portable` parameter it reached no frame. Unchecked, `g()` reads `y` after the `with` body ended.
//~ ERROR R-HandOut @8
//~ ERROR W-FnValue @10
//~ ERROR W-FnValue @11
//~ UNCHECKED violation borrow-liveness
effect E { fallible op go(f: fn() -> Int portable) -> Unit; }
handler H for E { fallible go(f: fn() -> Int portable) { abort(f) } }
fn main() -> Int {
    let g = with h = H { let y = 3; h.go(|| -> Int { y }); || -> Int { 0 } };
    g()
}
