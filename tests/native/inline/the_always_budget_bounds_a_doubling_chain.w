// The function budget (`native::budget`): the generator at depth 16 with every `h` marked
// `#[inline(always)]`, which unbounded made clang abort after 18 s (the review's P1-1; depth 13
// built in 92 s), builds in about the unhinted time, notes each demoted `h` at its `fn` line
// with what it would add to the function past the budget and that function's total, and prints
// what the unhinted build prints (`weir run` runs out of fuel on it).
// Replaces tests/native/inline.rs `the_always_budget_bounds_a_doubling_chain`.
#[inline(always)]
fn h0(x: u64) -> u64 {
    let a = h1(x +% 1u64);
    let b = h1(bit_xor(a, 5u64));
    if b > a { b -% a } else { a +% b }
}
#[inline(always)]
fn h1(x: u64) -> u64 {
    let a = h2(x +% 2u64);
    let b = h2(bit_xor(a, 7u64));
    if b > a { b -% a } else { a +% b }
}
#[inline(always)]
fn h2(x: u64) -> u64 {
    let a = h3(x +% 3u64);
    let b = h3(bit_xor(a, 9u64));
    if b > a { b -% a } else { a +% b }
}
#[inline(always)]
fn h3(x: u64) -> u64 {
    let a = h4(x +% 4u64);
    let b = h4(bit_xor(a, 11u64));
    if b > a { b -% a } else { a +% b }
}
#[inline(always)]
fn h4(x: u64) -> u64 {
    let a = h5(x +% 5u64);
    let b = h5(bit_xor(a, 13u64));
    if b > a { b -% a } else { a +% b }
}
#[inline(always)]
fn h5(x: u64) -> u64 {
    let a = h6(x +% 6u64);
    let b = h6(bit_xor(a, 15u64));
    if b > a { b -% a } else { a +% b }
}
#[inline(always)]
fn h6(x: u64) -> u64 {
    let a = h7(x +% 7u64);
    let b = h7(bit_xor(a, 17u64));
    if b > a { b -% a } else { a +% b }
}
#[inline(always)]
fn h7(x: u64) -> u64 {
    let a = h8(x +% 8u64);
    let b = h8(bit_xor(a, 19u64));
    if b > a { b -% a } else { a +% b }
}
#[inline(always)]
fn h8(x: u64) -> u64 {
    let a = h9(x +% 9u64);
    let b = h9(bit_xor(a, 21u64));
    if b > a { b -% a } else { a +% b }
}
#[inline(always)]
fn h9(x: u64) -> u64 {
    let a = h10(x +% 10u64);
    let b = h10(bit_xor(a, 23u64));
    if b > a { b -% a } else { a +% b }
}
#[inline(always)]
fn h10(x: u64) -> u64 {
    let a = h11(x +% 11u64);
    let b = h11(bit_xor(a, 25u64));
    if b > a { b -% a } else { a +% b }
}
#[inline(always)]
fn h11(x: u64) -> u64 {
    let a = x *% 11400714819323198485u64;
    a = bit_xor(a, shr_proved(a, 29u32));
    if bit_and(a, 1u64) == 0u64 { a +% 17u64 } else { a *% 3u64 }
}
fn main() -> Int {
    let s: u64 = 0u64;
    for i in 0..10 { s = s +% h0(wrap<Int, u64>(i)) };
    wrap<u64, Int>(rem_proved(s, 1000u64))
}

//> outcome: value 352
//> trace:
