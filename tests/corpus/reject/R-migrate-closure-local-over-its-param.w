// corpus.md §5.K.207 R-migrate-closure-local-over-its-param ❌ R-Migrate: a closure called by name suspends while a local of its own borrows its parameter, which borrows an `affine` value
// The closure's own locals wait where its body does.
//~ ERROR R-Migrate @9
//~ UNCHECKED violation migration
struct A: forget affine { v: Int }
fn main() -> Int { with io = WorkStealing {
 let a = A { v: 1 };
 let b = 2;
let f = |r: &Int| -> Int { let rr = &r; io.readable(); **rr }; f(&a.v)
} }
