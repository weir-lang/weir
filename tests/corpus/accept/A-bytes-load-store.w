// corpus.md §5.Z.1 A-bytes-load-store ✅ R-Bytes: `load_be` and `load_le` read the bytes 01..08 most significant first or last at `u64`, `u32` and `u16`, at an offset and through a sub-slice view; `store_be` and `store_le` write bytes that `byte_at` reads back and the other order reassembles reversed; a signed `T` reads two's complement, and a store's `T` is its operand's; `str_load_be` and `str_load_le` read a `Str`'s bytes (decision 3899)
// Every one of the 24 checks holds, in the interpreter and natively (one `align 1` load or store, through `llvm.bswap` for the big-endian forms on a little-endian host). The operands make each order, width and offset give a distinct value. The windows of a `Array[n] u8` at constant offsets are proved; those of a `slice` result and of a `Str` local, whose lengths the facts here do not bound, go through `[p]`.
//~ OUTCOME value 24
fn one(ok: Bool) -> Int {
    if ok { 1 } else { 0 }
}

fn main[p: Panic]() -> Int {
    let b: Array[8] u8 = array_repeat(0u8, 8);
    byte_set(array_view_mut(&mut b), 0, 1u8);
    byte_set(array_view_mut(&mut b), 1, 2u8);
    byte_set(array_view_mut(&mut b), 2, 3u8);
    byte_set(array_view_mut(&mut b), 3, 4u8);
    byte_set(array_view_mut(&mut b), 4, 5u8);
    byte_set(array_view_mut(&mut b), 5, 6u8);
    byte_set(array_view_mut(&mut b), 6, 7u8);
    byte_set(array_view_mut(&mut b), 7, 8u8);
    let c: Array[8] u8 = array_repeat(0u8, 8);
    store_be<u32>(array_view_mut(&mut c), 1, 287454020u32);
    store_le[p](slice_mut(array_view_mut(&mut c), 4, 8), 1, 41394u16);
    let d: Array[8] u8 = array_repeat(0u8, 8);
    store_le<u64>(array_view_mut(&mut d), 0, 578437695752307201u64);
    let e: Array[4] u8 = array_repeat(0u8, 4);
    store_be(array_view_mut(&mut e), 0, wrap<u32, i32>(4294901244u32));
    let s = "ABCDEFGH";
    one(load_be<u64>(array_view(&b), 0) == 72623859790382856u64)
        +% one(load_le<u64>(array_view(&b), 0) == 578437695752307201u64)
        +% one(load_be<u32>(array_view(&b), 2) == 50595078u32)
        +% one(load_le<u32>(array_view(&b), 2) == 100992003u32)
        +% one(load_be<u16>(array_view(&b), 5) == 1543u16)
        +% one(load_le<u16>(array_view(&b), 5) == 1798u16)
        +% one(load_be<u8>(array_view(&b), 7) == 8u8)
        +% one(load_be<u32>[p](slice(array_view(&b), 2, 6), 0) == 50595078u32)
        +% one(load_le<u16>[p](slice(array_view(&b), 4, 8), 2) == 2055u16)
        +% one(byte_at(array_view(&c), 1) == 17u8)
        +% one(byte_at(array_view(&c), 4) == 68u8)
        +% one(load_le<u32>(array_view(&c), 1) == 1144201745u32)
        +% one(byte_at(array_view(&c), 5) == 178u8)
        +% one(byte_at(array_view(&c), 6) == 161u8)
        +% one(load_be<u16>(array_view(&c), 5) == 45729u16)
        +% one(byte_at(array_view(&c), 0) == 0u8)
        +% one(byte_at(array_view(&c), 7) == 0u8)
        +% one(load_be<u64>(array_view(&d), 0) == 72623859790382856u64)
        +% one(load_be<i16>(array_view(&e), 0) == wrap<u16, i16>(65534u16))
        +% one(load_le<i16>(array_view(&e), 0) == wrap<u16, i16>(65279u16))
        +% one(load_be<i32>(array_view(&e), 0) == wrap<u32, i32>(4294901244u32))
        +% one(load_le<i32>(array_view(&e), 0) == wrap<u32, i32>(4244504319u32))
        +% one(str_load_be<u32>[p](s, 0) == 1094861636u32)
        +% one(str_load_le<u32>[p](s, 4) == 1212630597u32)
}
