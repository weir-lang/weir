// corpus.md §5.Z.2 R-bytes-put-str-overflow ❌ R-PanicSite

// `put_str` panics when the copy does not fit, so it needs a `Panic` capability in scope. `main` has none.
//~ ERROR R-PanicSite @7
fn main() -> Int {
    let b: Bytes[2] = bytes_new(2);
    let end = put_str(&mut b, 0usize, "hello");
    0
}
