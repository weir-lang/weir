// A `Result` whose `Err` variant is built over a 1 MiB byte array payload type is returned and
// matched by value.
// Replaces tests/native.rs `result_bytes_err_at_max_differential`.
fn get() -> Result<Array[1048576] u8, Int> {
    Err<Array[1048576] u8, Int>(3)
}
fn main() -> Int {
    match get() { Ok(b) => if bytes_len(array_view(&b)) == 1048576usize { 1 } else { 0 }, Err(e) => e }
}

//> outcome: value 3
//> trace:
