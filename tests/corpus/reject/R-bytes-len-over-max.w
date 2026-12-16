// corpus.md §5.K.26 R-bytes-len-over-max ❌ W-Type: `array_repeat` takes a literal length from 0 to 1048576, so 1048577 is refused

//~ ERROR W-Type @5
fn main() -> Int {
    let b = array_repeat(0u8, 1048577);
    0
}
