// corpus.md §5.K.68 R-store-box-owner-holds-kernel ❌ R-Escape: a store into a call's `Box[a] R` lands in what the box reaches, the owner `a` among them, so `a` depends on the box once it is destroyed
// A call's result reaches the owners of its arguments' regions (`region_owners`), and a store through it gains every node it reaches whose type may hold the borrow: an owner's region storage may hold anything (`parts_in` is opaque at an owner). The model read an owner as storage holding no borrow, so `a` gained nothing and the destroyed `b` went unreported.
//~ ERROR R-Escape @12
//~ ERROR R-Escape @13
struct R: forget { f1: Int, f2: &Int }
fn pass(b: Box[_] R) -> Box[_] R { b }
fn main[al: Alloc]() -> Int {
    let x = 6;
    let a = arena[al]();
    let b = with a { pass(new[a.alloc] R { f2: &x, f1: 3 }) };
    b.f2 = &b.f1;
    destroy[a.free] b;
    0 }
