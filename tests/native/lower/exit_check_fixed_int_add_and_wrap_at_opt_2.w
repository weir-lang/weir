// Exit check 7: at `-O2`, `add[p](a, b)` on `i32` under `PanicIsFatal` lowers to one `add` +
// overflow test (`@llvm.sadd.with.overflow.i32`) with the trap path marked cold (`!prof !0`,
// calling `@weir_rt_fatal`) and no call on the fast path; `+%` lowers to a plain `add`.
// Replaces tests/native.rs `exit_check_fixed_int_add_and_wrap_at_opt`.
fn wrap_step(a: i32, b: i32) -> i32 {
    a +% b
}
fn main() -> i32 {
    let a = if coin() { 2000000000i32 } else { 100i32 };
    let b = if coin() { 1000000000i32 } else { 200i32 };
    wrap_step(a, b)
}

//> outcome: value 300
//> trace:
