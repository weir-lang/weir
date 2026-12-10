// corpus.md §5.W.21 R-float-from-lossy ❌ R-Convert: `from<i64, f64>` is not exact (an `i64` may need 64 significand bits): `nearest` or `try_from`
//~ ERROR R-Convert @5
// Static only (systems.md §1.7, decision 3863).
fn main() -> Int {
    let x = from<i64, f64>(5i64);
    0
}
//| let x = f64::from(5i64);
