// corpus.md §5.K.26 R-bytes-len-over-max ❌ W-Type: `bytes_new` takes a literal length from 0 to 1048576, so 1048577 is refused

//~ ERROR W-Type @5
fn main() -> Int {
    let b = bytes_new(1048577);
    0
}
