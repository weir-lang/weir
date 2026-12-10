// corpus.md §5.K.40 R-generic-second-param-linear-field ❌ R-Linear: `P<A, B>`'s field of type `A` is linear at `P<L, Int>`
// A field of a type parameter's type is that parameter's argument, found by its position among the type parameters (`Instance::field`, decision 564). Linear monitor. (kills `src/check/index.rs:270:83: replace == with != in Instance<'a>::field`: the field would be `Int`, the other parameter's)
//~ ERROR R-Linear @8
//~ UNCHECKED violation linear
struct L: linear { n: Int }
struct P<A: linear, B>: forget { a: A }
fn main() -> Int {
    let p: P<L, Int> = P<L, Int> { a: L { n: 1 } };
    0
}
