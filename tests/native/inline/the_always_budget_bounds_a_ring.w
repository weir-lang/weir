// A recursion of `always` functions (the review's ring of six, each calling the next at six
// sites: 71.6 s against 0.08 s unhinted, no note, and a ring of eight with 40-line bodies the
// OOM killer at 12 GB) is demoted whole: it builds in about the unhinted time, notes each of
// its functions and the one it calls, and prints what the unhinted build prints.
// Replaces tests/native/inline.rs `the_always_budget_bounds_a_ring`.
#[inline(always)]
fn m0(x: u64, n: Int) -> u64 {
    if n <= 0 { return x } else { () };
    let a = x;
    a = bit_xor(a, shr_proved(a, 1u32)) *% 11400714819323198485u64;
    a = bit_xor(a, shr_proved(a, 2u32)) *% 11400714819323198484u64;
    a = bit_xor(a, shr_proved(a, 3u32)) *% 11400714819323198483u64;
    a = bit_xor(a, shr_proved(a, 4u32)) *% 11400714819323198482u64;
    a = bit_xor(a, shr_proved(a, 5u32)) *% 11400714819323198481u64;
    a = m1(a +% 0u64, n -% 1);
    a = m1(a +% 1u64, n -% 2);
    a = m1(a +% 2u64, n -% 3);
    a = m1(a +% 3u64, n -% 4);
    a = m1(a +% 4u64, n -% 5);
    a = m1(a +% 5u64, n -% 6);
    a
}
#[inline(always)]
fn m1(x: u64, n: Int) -> u64 {
    if n <= 0 { return x } else { () };
    let a = x;
    a = bit_xor(a, shr_proved(a, 1u32)) *% 11400714819323198485u64;
    a = bit_xor(a, shr_proved(a, 2u32)) *% 11400714819323198484u64;
    a = bit_xor(a, shr_proved(a, 3u32)) *% 11400714819323198483u64;
    a = bit_xor(a, shr_proved(a, 4u32)) *% 11400714819323198482u64;
    a = bit_xor(a, shr_proved(a, 5u32)) *% 11400714819323198481u64;
    a = m2(a +% 0u64, n -% 1);
    a = m2(a +% 1u64, n -% 2);
    a = m2(a +% 2u64, n -% 3);
    a = m2(a +% 3u64, n -% 4);
    a = m2(a +% 4u64, n -% 5);
    a = m2(a +% 5u64, n -% 6);
    a
}
#[inline(always)]
fn m2(x: u64, n: Int) -> u64 {
    if n <= 0 { return x } else { () };
    let a = x;
    a = bit_xor(a, shr_proved(a, 1u32)) *% 11400714819323198485u64;
    a = bit_xor(a, shr_proved(a, 2u32)) *% 11400714819323198484u64;
    a = bit_xor(a, shr_proved(a, 3u32)) *% 11400714819323198483u64;
    a = bit_xor(a, shr_proved(a, 4u32)) *% 11400714819323198482u64;
    a = bit_xor(a, shr_proved(a, 5u32)) *% 11400714819323198481u64;
    a = m3(a +% 0u64, n -% 1);
    a = m3(a +% 1u64, n -% 2);
    a = m3(a +% 2u64, n -% 3);
    a = m3(a +% 3u64, n -% 4);
    a = m3(a +% 4u64, n -% 5);
    a = m3(a +% 5u64, n -% 6);
    a
}
#[inline(always)]
fn m3(x: u64, n: Int) -> u64 {
    if n <= 0 { return x } else { () };
    let a = x;
    a = bit_xor(a, shr_proved(a, 1u32)) *% 11400714819323198485u64;
    a = bit_xor(a, shr_proved(a, 2u32)) *% 11400714819323198484u64;
    a = bit_xor(a, shr_proved(a, 3u32)) *% 11400714819323198483u64;
    a = bit_xor(a, shr_proved(a, 4u32)) *% 11400714819323198482u64;
    a = bit_xor(a, shr_proved(a, 5u32)) *% 11400714819323198481u64;
    a = m4(a +% 0u64, n -% 1);
    a = m4(a +% 1u64, n -% 2);
    a = m4(a +% 2u64, n -% 3);
    a = m4(a +% 3u64, n -% 4);
    a = m4(a +% 4u64, n -% 5);
    a = m4(a +% 5u64, n -% 6);
    a
}
#[inline(always)]
fn m4(x: u64, n: Int) -> u64 {
    if n <= 0 { return x } else { () };
    let a = x;
    a = bit_xor(a, shr_proved(a, 1u32)) *% 11400714819323198485u64;
    a = bit_xor(a, shr_proved(a, 2u32)) *% 11400714819323198484u64;
    a = bit_xor(a, shr_proved(a, 3u32)) *% 11400714819323198483u64;
    a = bit_xor(a, shr_proved(a, 4u32)) *% 11400714819323198482u64;
    a = bit_xor(a, shr_proved(a, 5u32)) *% 11400714819323198481u64;
    a = m5(a +% 0u64, n -% 1);
    a = m5(a +% 1u64, n -% 2);
    a = m5(a +% 2u64, n -% 3);
    a = m5(a +% 3u64, n -% 4);
    a = m5(a +% 4u64, n -% 5);
    a = m5(a +% 5u64, n -% 6);
    a
}
#[inline(always)]
fn m5(x: u64, n: Int) -> u64 {
    if n <= 0 { return x } else { () };
    let a = x;
    a = bit_xor(a, shr_proved(a, 1u32)) *% 11400714819323198485u64;
    a = bit_xor(a, shr_proved(a, 2u32)) *% 11400714819323198484u64;
    a = bit_xor(a, shr_proved(a, 3u32)) *% 11400714819323198483u64;
    a = bit_xor(a, shr_proved(a, 4u32)) *% 11400714819323198482u64;
    a = bit_xor(a, shr_proved(a, 5u32)) *% 11400714819323198481u64;
    a = m0(a +% 0u64, n -% 1);
    a = m0(a +% 1u64, n -% 2);
    a = m0(a +% 2u64, n -% 3);
    a = m0(a +% 3u64, n -% 4);
    a = m0(a +% 4u64, n -% 5);
    a = m0(a +% 5u64, n -% 6);
    a
}
fn main() -> Int {
    let s: u64 = 0u64;
    for i in 0..10 { s = s +% m0(wrap<Int, u64>(i), 8) };
    wrap<u64, Int>(rem_proved(s, 1000u64))
}

//> outcome: value 160
//> trace:
