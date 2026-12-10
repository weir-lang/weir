// corpus.md §5.K.34 R-clause-store-first-param ❌ R-Escape: a clause stores its first parameter through its second, so the perform crosses arguments
// `put` stores `x` through `s` (`OpResult::args`), so `h.put(&inner, &mut s)` makes `s` borrow `inner`, which ends first. The referent of the first parameter is found as well as a later one's. Unchecked, `*s.r` reads `inner` after its scope. (kills `src/check/handlers.rs:2457:31: replace + with - in Checker<'p>::clause_escape`)
//~ ERROR R-Escape @12
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
effect Put { tail op put(x: keep &Int, s: &mut S) -> Unit; }
handler H() for Put { tail put(x: &Int, s: &mut S) { s.r = x } }
fn main() -> Int {
    let outer = 1;
    let s = S { r: &outer };
    with h = H() {
        { let inner = 2; h.put(&inner, &mut s) };
        *s.r
    }
}
