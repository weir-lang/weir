// corpus.md §5.W.15 R-shift-panic-site ❌ R-PanicSite
// `shl` traps when its amount is outside `0..64` (decision 446), so under a declared empty row it needs `Panic`. The `n = 64` path performs `panic` with no capability (`UNCHECKED violation ambient`).
//~ ERROR R-PanicSite @6
//~ UNCHECKED violation ambient
pub fn scale(a: Int, n: Int) -> Int {
    shl(a, n)
}
fn main() -> Int {
    scale(1, 64)
}
//| pub fn scale(a: Int, n: Int) -> Int { a << n }
