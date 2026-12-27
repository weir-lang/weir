// corpus.md §5.S.2 R-escape-self-reborrow-copied ❌ R-Escape: `c = s.w; s.p = &*c; s` hands back `s` with a borrow taken through its own `&mut` by way of a copy of it (decision 16733)
// `s.p = &*s.w` depends on `s` by name and was refused (R-escape-self-reborrow-handed). The copy's origins do not name `s`, though its loan is taken through the one `s` holds. Unchecked, the caller writes `*s.w` and frozen-referent reports the read of `*s.p`.
//~ ERROR R-Escape @10
//~ UNCHECKED violation frozen-referent
struct S: forget { p: &Int, w: &mut Int }
fn make(w: &mut Int, z: &Int) -> S {
    let s = S { p: z, w: w };
    let c = s.w;
    s.p = &*c;
    s
}
fn main() -> Int {
    let o = 41;
    let z = 0;
    let s = make(&mut o, &z);
    *s.w = 5;
    *s.p
}
