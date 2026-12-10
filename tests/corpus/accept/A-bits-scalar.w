// corpus.md §5.W.24 A-bits-scalar ✅ W-Type: `count_ones`, `leading_zeros`, `trailing_zeros`, `swap_bytes`, `rotate_left` and `rotate_right` on `u8`, `i16`, `u64`: each result has the operand's type, a zero's counts are the width, a signed operand counts its two's-complement bits, a rotation amount is taken modulo the width from its bits (`-3i16` rotates right by 13), and an 8-bit `swap_bytes` is the identity (decision 3882)
// Every one of the 16 checks holds, in the interpreter and natively (`llvm.ctpop`/`ctlz`/`cttz`/`bswap`/`fshl`/`fshr`).
//~ OUTCOME value 16
//~ EVERY value 16
fn one(ok: Bool) -> Int {
    if ok { 1 } else { 0 }
}

fn main() -> Int {
    let a = 240u8;
    let z = 0u8;
    let c = wrap<u16, i16>(65534u16);
    let b = 72623859790382856u64;
    one(count_ones(a) == 4u8)
        +% one(leading_zeros(a) == 0u8)
        +% one(trailing_zeros(a) == 4u8)
        +% one(leading_zeros(z) == 8u8)
        +% one(trailing_zeros(z) == 8u8)
        +% one(count_ones(c) == 15i16)
        +% one(leading_zeros(c) == 0i16)
        +% one(trailing_zeros(c) == 1i16)
        +% one(swap_bytes(c) == wrap<u16, i16>(65279u16))
        +% one(swap_bytes(b) == 578437695752307201u64)
        +% one(swap_bytes(a) == a)
        +% one(rotate_left(c, 3i16) == wrap<u16, i16>(65527u16))
        +% one(rotate_right(c, wrap<u16, i16>(65533u16)) == wrap<u16, i16>(65527u16))
        +% one(rotate_left(c, 19i16) == wrap<u16, i16>(65527u16))
        +% one(rotate_right(1u8, 1u8) == 128u8)
        +% one(rotate_left(129u8, 1u8) == 3u8)
}
