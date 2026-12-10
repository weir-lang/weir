// corpus.md §5.K.34 A-footprint-reflect-field-borrow ✅ R-Footprint, W-FieldLoop: `&mut w.n.[f]` writes below `w.n`, which holds no shape, so a payload borrow survives the call
// A write through `x.[f]` may write any field of `x` (W-FieldLoop clause 4), here `w.n`: `set`'s footprint is `{n}`, and `p`, a payload borrow through `w.o`, survives. Value 4. (kills `src/check/footprint.rs:175:13: delete match arm ExprKind::ReflectField(b, _) in Checker<'_>::param_path`: the footprint would be everything) R-footprint-reflect-field-borrow borrows `e` directly instead (decision 7187).
//~ OUTCOME value 4
enum Opt: forget copy { Full(Int), Empty }
struct N: forget copy { a: Int, b: Int }
struct W: forget copy { o: &mut Opt, n: N }
fn set(w: &mut W) -> Unit { comptime for f in fields<N>() { let r = &mut w.n.[f]; () } }
fn main() -> Int {
    let e = Full(4);
    let w = W { o: &mut e, n: N { a: 0, b: 0 } };
    match &*w.o { Full(p) => { set(&mut w); *p }, Empty => 0 }
}
