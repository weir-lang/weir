// corpus.md §5.K.68 A-kernel-field-store-type-filtered ✅ R-Escape: `x.p = &y` reaches `w` through `x.q = &w`, but an `&Bool` cannot point at `y`, an `Int`, so `w` does not come to borrow it
// A store into part of a place gives the root and what it reaches only what each one's type may hold (`may_hold`, `may_borrow_into`): `w: &Bool` points at no part of an `Int`, so `y`'s end leaves `w` holding nothing of it and reading `*w` after is fine (R-Escape clause 9). `KW.check` gave every reached holder that carries a borrow all the stored origins (model gap, decision 2381), and reported `w` holding `y` at the block's end.
//~ OUTCOME value 0
struct R: forget { p: &Int, q: &&Bool }
fn main() -> Int {
    let a = 1;
    let b = true;
    let w = &b;
    let v = {
        let y = 1;
        let x = R { p: &a, q: &w };
        x.p = &y;
        0
    };
    if *w { v } else { 1 }
}
