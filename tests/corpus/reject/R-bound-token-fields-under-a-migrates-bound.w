// corpus.md §5.K.207 R-bound-token-fields-under-a-migrates-bound ❌ R-Bound: a function moves the task by `mv: Io migrates` and performs on `g` after; the `g` supplied has fields that borrow an `affine` value
// `g` must be `portable` there, whether its bound says so or the body does.
//~ ERROR R-Bound @12
//~ UNCHECKED violation migration
struct A: forget affine { v: Int }
effect X { tail op x() -> Int; }
handler G(r: &Int) for X shared { tail x() { *self.r } }
fn go[g: X, mv: Io migrates]() -> Int { mv.readable(); g.x() }
fn main() -> Int { with io = WorkStealing {
 let a = A { v: 1 };
 let b = 2;
with g = G(&a.v) { go[g, io]() }
} }
