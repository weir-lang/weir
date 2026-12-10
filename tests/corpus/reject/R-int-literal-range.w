// corpus.md §5.W R-int-literal-range ❌ R-IntLit
// An integer literal out of its expected fixed-width type's range (`let x: u8 = 256;`) is R-IntLit.
//~ ERROR R-IntLit @5
fn main() -> u8 {
    let x: u8 = 256;
    x
}
//| let x: u8 = 256;
