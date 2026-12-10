// corpus.md §5.W R-int-trap-no-panic ❌ R-PanicSite
// A declared empty row with a trapping `add`: Core W `add` has no `Panic` capability to name. On the path where `a + b` overflows, the trap performs `panic` with no capability (`UNCHECKED violation ambient`).
//~ ERROR R-PanicSite @6
//~ UNCHECKED violation ambient
pub fn total(a: u32, b: u32) -> u32 {
    add(a, b)
}
fn main() -> u32 {
    total(4294967295u32, 1u32)
}
//| pub fn total(a: u32, b: u32) -> u32 { a + b }      // declared row {}: no panic
