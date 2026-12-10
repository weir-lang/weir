// corpus.md §5.W R-int-mixed-width ❌ W-Type
// Fixed-width arithmetic and comparisons require both operands to have the same type (`a: u8`, `b: u32`); there is no implicit promotion.
//~ ERROR W-Type @6
//~ ERROR W-Type @7
pub fn mix[p: Panic](a: u8, b: u32) -> u8 {
    let cmp = a < b;
    if cmp { a +% b } else { add[p](a, b) }
}
fn main[pn: Panic]() -> u8 {
    mix[pn](1, 2)
}
//| a + b  // with a: u8, b: u32
