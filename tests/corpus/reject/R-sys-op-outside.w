// corpus.md §5.R.6 R-sys-op-outside ❌ R-Device: a device op is written only as `slot_submit`'s last operand or `sys_run`'s only operand, so a `Sys` in scope does not let an op stand alone as the result

//~ ERROR R-Device @5
effect Dev { tail op nap(n: Int) -> Int; }
fn g() -> Result<Fd, Int> { op_listen(b"\x04\x00\x01\x00\x7f\x00\x00\x01", 1, 0) }
fn main() -> Int { 1 }
