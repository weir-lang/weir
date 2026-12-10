// corpus.md §5.K.30 A-portable-second-arg ✅ R-TypeBound: `unsafe portable(U)` follows the argument named U, not the first type parameter
// The first argument is affine, so only the second argument decides the struct's portability.
//~ OUTCOME value 3
struct Af: forget affine { v: Int }
struct Pr<T, U>: forget unsafe portable(U) { x: U }
fn keep<T: portable>(x: &T) -> Unit {}
fn main() -> Int {
    let p = Pr<Af, Int> { x: 3 };
    keep<Pr<Af, Int>>(&p);
    3
}
