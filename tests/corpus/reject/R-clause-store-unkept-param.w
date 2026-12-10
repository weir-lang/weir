// corpus.md §5.L.4 R-clause-store-unkept-param ❌ R-HandOut: a clause stores a parameter its op does not declare `keep` through another parameter, reported at the store in the clause
// `put` declares `x: &Int`, not `x: keep &Int`, so no clause of any handler may store what `x` reaches through `s` past the perform (R-HandOut clause 4): every perform of `put` crosses no arguments, so the store is the clause's error, not the caller's (decision 647). With `keep` it is R-clause-store-first-param, reported at the perform. Unchecked, `*s.r` reads `inner` after its scope (borrow-liveness monitor).
//~ ERROR R-HandOut @7
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
effect Put { tail op put(x: &Int, s: &mut S) -> Unit; }
handler H() for Put { tail put(x: &Int, s: &mut S) { s.r = x } }
fn main() -> Int {
    let outer = 1;
    let s = S { r: &outer };
    with h = H() {
        { let inner = 2; h.put(&inner, &mut s) };
        *s.r
    }
}
//| struct S { r: &Int }
//| effect Put { fn put(x: &Int, s: &mut S); }
//| handler H for Put { fn put(x: &Int, s: &mut S) { s.r = x } }
//| fn main() -> Int {
//|     let outer = 1;
//|     let s = S { r: &outer };
//|     with H {
//|         { let inner = 2; put(&inner, &mut s) };
//|         *s.r
//|     }
//| }
