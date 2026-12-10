// corpus.md §5.W.14 R-int-div-unproved ❌ R-PanicSite
// `div` on `Int` under a declared empty row: a zero divisor traps, so `/` is a `div[p]` built-in that needs `Panic` (decision 445). The `count == 0` path performs `panic` with no capability (`UNCHECKED violation ambient`).
//~ ERROR R-PanicSite @6
//~ UNCHECKED violation ambient
pub fn avg(total: Int, count: Int) -> Int {
    div(total, count)
}
fn main() -> Int {
    avg(10, 0)
}
//| pub fn avg(total: Int, count: Int) -> Int { total / count }
