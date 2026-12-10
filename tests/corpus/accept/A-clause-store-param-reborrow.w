// corpus.md §5.K.48 A-clause-store-param-reborrow ✅ R-Escape: a clause stores a reborrow of its `keep` parameter through its `&mut` one (value 7)
// (kills `src/check/handlers.rs:2976:25: replace || with && in Checker<'p>::clause_escape`) what the clause stores through `dst` reaches the loan marker of the reborrow `&*src`, which `clause_escape` admits as outer storage without its being a shape node too.
//~ OUTCOME value 7
struct S: forget { r: &Int }
effect Put { tail op put(dst: &mut S, src: keep &Int) -> Unit; }
handler H for Put { tail put(dst: &mut S, src: &Int) { (*dst).r = &*src; } }
fn main() -> Int {
    let z = 0;
    let w = 7;
    let s = S { r: &z };
    with h = H { h.put(&mut s, &w); *s.r }
}
