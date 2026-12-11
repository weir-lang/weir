// corpus.md §5.Z.1 R-bytes-align-offset-str ❌ W-Type: `bytes_align_offset` of a `Str`: it takes a borrow of bytes, as the other byte built-ins, and `str_bytes(s)` is a string's view (decision 14010)
// Static only; unchecked, the run refuses the operand as ill-formed.
//~ ERROR W-Type @6
//~ UNCHECKED ill-formed
fn main() -> Int {
    let n = bytes_align_offset("abc", 4usize);
    1
}
