// Decision 4336:
// Replaces tests/native.rs `getrandom_real_backends`.
fn main[sy: Sys]() -> Int {
    let big: Array[65536] u8 = array_repeat(0u8, 65536);
    let w: Array[8] u8 = array_repeat(0u8, 8);
    sys_run[sy](op_getrandom(array_view_mut(&mut big)));
    sys_run[sy](op_getrandom(array_view_mut(&mut w)));
    let x = bit_xor(load_le<u64>(array_view(&big), 0), load_le<u64>(array_view(&big), 65528));
    wrap<u64, Int>(bit_xor(x, load_le<u64>(array_view(&w), 0)))
}

//> outcome: value 2039000478797529741
//> trace:
