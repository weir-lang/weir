// corpus.md §5.K.196 A-mut-gate-new-box-hint ✅ W-Type: `new[al] (7)` where a `Box[heap] u8` is expected reads its unsuffixed value as a `u8`: the expected box's contents type is the value's hint
// (kills `src/check/expr.rs:662:29: delete match arm Some(Ty::Boxed(_, t)) in Checker<'p>::check_expr_kind`, as of b3dd1345, under which `7` stayed an `Int` and the `let` was W-Type) Value 7.
//~ OUTCOME value 7
fn main[al: Alloc, fr: Free]() -> Int {
    let b: Box[heap] u8 = new[al] (7);
    let n = from<u8, Int>(*b);
    destroy[fr] b;
    n
}
