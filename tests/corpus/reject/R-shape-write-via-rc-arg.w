// corpus.md §5.K.90 R-shape-write-via-rc-arg ❌ R-Escape, R-ShapeStable, W-Type, R-Spawn: a callee handed `&Rc[_] &mut W` may replace `w.o`'s variant through the cell while `p` borrows the payload (decision 775)
// (kills `src/check/index.rs:1686:13: delete match arm … Ty::Rc(_, _, t) … in Index<'p>::writes_variant_in`) The borrow into the payload is already through a non-unique path (R-ShapeStable); `clr`'s write through the `Rc`'s `&mut` is W-Type's (read-only there, W-Type clause 15); the call retires the shape `p` depends on (R-Escape, as before decision 6721; from 6721 until decision 7770 R-Loan reported the call ending `p`'s loan instead). Unchecked, the payload borrow is read after the enum became `Empty` (shape).
//~ ERROR W-Type @10
//~ ERROR R-Escape @14
//~ ERROR R-ShapeStable @14
//~ ERROR R-Spawn @14
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
struct W: forget { o: Opt }
fn clr(r: &Rc[_] &mut W) -> Unit { (***r).o = Empty }
fn main[al: Alloc, fr: Free]() -> Int {
    let w = W { o: Full(4) };
    let c = rc[al](&mut w);
    let v = match &(**c).o { Full(p) => { clr(&c); *p }, Empty => 0 };
    destroy c;
    v
}
