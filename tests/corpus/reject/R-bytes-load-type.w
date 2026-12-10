// corpus.md §5.Z.2 R-bytes-load-type ❌ W-Type
// A word built-in's `T` is a fixed-width integer: `Bool`, `Int` (named, or a store's unsuffixed operand) and `f64` are not. A store's operand has type `T` and the offset is a `usize`; a `str_load` reads a `Str`, not a view; a window is read through a `&Bytes` view, not a `Bytes` value, and a store writes through a `&mut Bytes`, not a shared view.
//~ ERROR W-Type @15
//~ ERROR W-Type @16
//~ ERROR W-Type @17
//~ ERROR W-Type @18
//~ ERROR W-Type @19
//~ ERROR W-Type @20
//~ ERROR W-Type @21
//~ ERROR W-Type @22
//~ ERROR W-Type @23
//~ UNCHECKED ill-formed
fn main[p: Panic]() -> Int {
    let b: Bytes[8] = bytes_new(8);
    let x = load_be<Bool>[p](&b, 0);
    let y = load_le<Int>[p](&b, 0);
    store_be[p](&mut b, 0, 5);
    let z = load_be<f64>[p](&b, 0);
    store_be<u16>[p](&mut b, 0, 1u32);
    let t = load_le<u16>[p](&b, 1u32);
    let u = str_load_le<u16>[p](&b, 0);
    store_le<u16>[p](&b, 0, 1u16);
    let w = load_le<u8>[p](b, 0);
    0
}
