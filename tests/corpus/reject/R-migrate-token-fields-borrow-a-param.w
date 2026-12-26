// corpus.md §5.K.207 R-migrate-token-fields-borrow-a-param ❌ R-Migrate: a function supplies such a function a capability whose fields borrow its own parameter; the caller hands it a borrow of an `affine` value
// What goes with the token is the caller's to answer for.
//~ ERROR R-Migrate @13
//~ UNCHECKED violation migration
struct A: forget affine { v: Int }
effect X { tail op x() -> Int; }
handler G(r: &Int) for X shared { tail x() { *self.r } }
fn go[g: X, mv: Io migrates]() -> Int { mv.readable(); g.x() }
fn f[mv: Io](p: &Int) -> Int { with g = G(p) { go[g, mv]() } }
fn main() -> Int { with io = WorkStealing {
 let a = A { v: 1 };
 let b = 2;
f[io](&a.v)
} }
