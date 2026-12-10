// A shift amount of another unsigned width than the shifted value (decision 9422), at the width
// boundary: amounts wider than the value (`u64`, `u16` on a `u8`), as wide (`u16` on a `u16`) and
// narrower (`u8` on a `u64`, `u32` on an `Int`), each in range at `bits - 1` and trapping at
// `bits`. A wide amount whose low bits are in range (`259u64`, `256u16` on a `u8`) still traps:
// native code narrows it saturating. `shl[p](5, 3u32)` shifts an `Int` by a `u32`, at `Int`.
handler CatchPanic for Panic {
    raise panic(m: Str) { event(m); 0 }
}
fn amount(k: u64) -> u64 { k }
fn main[p: Panic]() -> Int {
    let a = from<u8, Int>(shl[p](1u8, amount(7u64)));
    let b = from<u8, Int>(shr[p](128u8, 7u16));
    let c = with q = CatchPanic { event("u8 by u64 8"); from<u8, Int>(shl[q](1u8, amount(8u64))) };
    let d = with q = CatchPanic { event("u8 by u64 259"); from<u8, Int>(shl[q](1u8, amount(259u64))) };
    let e = with q = CatchPanic { event("u8 by u16 256"); from<u8, Int>(shr[q](1u8, 256u16)) };
    let f = from<u16, Int>(shr[p](shl[p](1u16, 15u16), 15u16));
    let g = with q = CatchPanic { event("u16 by u16 16"); from<u16, Int>(shl[q](1u16, 16u16)) };
    let h = wrap<u64, Int>(shr[p](shl[p](1u64, 63u8), 63u8));
    let i = with q = CatchPanic { event("u64 by u8 64"); wrap<u64, Int>(shl[q](1u64, 64u8)) };
    let j = with q = CatchPanic { event("u64 by u8 255"); wrap<u64, Int>(shr[q](1u64, 255u8)) };
    let k = shl[p](5, 3u32);
    let l = shr[p](shl[p](1, 62u32), 60u32);
    let m = with q = CatchPanic { event("Int by u32 64"); shl[q](1, 64u32) };
    let n = wrap<usize, Int>(shr[p](shl[p](1usize, amount(40u64)), 38u64));
    a +% b +% c +% d +% e +% f +% g +% h +% i +% j +% k +% l +% m +% n
}
