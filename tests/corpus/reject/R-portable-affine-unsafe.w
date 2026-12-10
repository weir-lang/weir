// corpus.md §5.K.30 R-portable-affine-unsafe ❌ R-TypeBound: an affine struct is not portable, even with `unsafe portable` over its argument
//~ ERROR R-TypeBound @7
struct Af<T>: forget affine unsafe portable(T) { x: Int }
fn keep<T: portable>(x: &T) -> Unit {}
fn main() -> Int {
    let p = Af<Int> { x: 3 };
    keep<Af<Int>>(&p);
    3
}
