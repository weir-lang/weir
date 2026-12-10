// corpus.md §5.W R-div-unproved ❌ R-PanicSite
// `div` on a fixed-width integer under a declared empty row: until M3's disequality facts, every `/` or `%` on a fixed-width type is a `div[p]`/`rem[p]` built-in that requires a `Panic` capability. On the path where `count == 0`, the trap performs `panic` with no capability (`UNCHECKED violation ambient`).
//~ ERROR R-PanicSite @6
//~ UNCHECKED violation ambient
pub fn avg(total: u32, count: u32) -> u32 {
    div(total, count)
}
fn main() -> u32 {
    avg(10u32, 0u32)
}
//| pub fn avg(total: u32, count: u32) -> u32 { total / count }
