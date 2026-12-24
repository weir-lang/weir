// corpus.md §5.K.68 A-store-box-field-of-itself ✅ value 0: a box's field is set to borrow its own payload and the box destroyed: the store lands in the box, never in the arena it lives in (R-Store clause 9; decision 16262). Was R-Escape
//~ OUTCOME value 0
struct R: forget { f1: Int, f2: &Int }
fn pass(b: Box[_] R) -> Box[_] R { b }
fn main[al: Alloc]() -> Int {
    let x = 6;
    let a = arena[al]();
    let b = with a { pass(new[a.alloc] R { f2: &x, f1: 3 }) };
    b.f2 = &b.f1;
    destroy[a.free] b;
    0 }
