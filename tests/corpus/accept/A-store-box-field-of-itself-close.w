// corpus.md §5.K.68 A-store-box-field-of-itself-close ✅ value 0: as A-store-box-field-of-itself, the body's `}` on a line of its own: the release at the block's end reads nothing of the box
//~ OUTCOME value 0
struct R: forget { f1: Int, f2: &Int }
fn pass(b: Box[_] R) -> Box[_] R { b }
fn main[al: Alloc]() -> Int {
    let x = 6;
    let a = arena[al]();
    let b = with a { pass(new[a.alloc] R { f2: &x, f1: 3 }) };
    b.f2 = &b.f1;
    destroy[a.free] b;
    0
}
