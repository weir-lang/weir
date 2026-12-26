// The prelude `Result` with a 1 MiB byte array in its `Ok` payload is returned from a function and
// matched by value.
// Replaces tests/native.rs `result_bytes_ok_at_max_differential`.
fn get() -> Result<Array[1048576] u8, Int> {
    Ok<Array[1048576] u8, Int>(array_repeat(0u8, 1048576))
}
fn main() -> Int {
    match get() { Ok(b) => if bytes_len(array_view(&b)) == 1048576usize { 1 } else { 0 }, Err(e) => e }
}

//> outcome: value 1
//> trace:
