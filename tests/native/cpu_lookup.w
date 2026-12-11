// `simd_lookup16` at each level `Widest` installs (`cpu.rs`, decision 14165): `pshufb` at
// x86-64-v2 and v3, the select tree of the baseline, each at 16, 32 and 64 lanes and with a
// table per 16 lanes, over all 256 index bytes (bits 4 to 7 set among them, which the built-in
// masks off) and tables of bytes from a generator whose seed a `coin()` chooses, so -O2 folds
// nothing. Each lane is checked against the table read by `array_get`: the value is -1 if one
// differs, else a hash of every lane.
fn mix(acc: Int, v: Int) -> Int { acc *% 31 +% v }
fn next(s: u64) -> u64 { s *% 6364136223846793005u64 +% 1442695040888963407u64 }

fn look16[i: Isa](v: Simd[16] u8, t: Simd[16] u8) -> Simd[16] u8 { simd_lookup16(v, t) }
fn look32[i: Isa](v: Simd[32] u8, t: Simd[16] u8) -> Simd[32] u8 { simd_lookup16(v, t) }
fn look64[i: Isa](v: Simd[64] u8, t: Simd[16] u8) -> Simd[64] u8 { simd_lookup16(v, t) }
fn chunk32[i: Isa](v: Simd[32] u8, t: Simd[32] u8) -> Simd[32] u8 { simd_lookup16(v, t) }
fn chunk64[i: Isa](v: Simd[64] u8, t: Simd[64] u8) -> Simd[64] u8 { simd_lookup16(v, t) }

// The hash `acc` of the lanes before mixed with the 64 lanes of `out`, or -1 if a lane differs
// from table `t` (its first 16 bytes when `whole`, else each 16 lanes' own) at indices `ix` or
// `acc` is -1.
fn checked[p: Panic](acc: Int, ix: &Array[64] u8, t: &Array[64] u8, whole: Bool, out: &Array[64] u8) -> Int {
    let acc = if acc == 0 -% 1 { return acc } else { acc };
    let k = 0usize;
    loop {
        if k < 64usize {
            let at = if whole { 0usize } else { bit_and(k, 48usize) };
            let want = array_get[p](t, at +% from<u8, usize>(bit_and(array_get(ix, k), 15u8)));
            let got = array_get(out, k);
            acc = if got == want { mix(acc, from<u8, Int>(got)) } else { return 0 -% 1 };
            k = k +% 1usize
        } else { break }
    };
    acc
}

fn check[i: Isa, p: Panic](seed: u64) -> Int {
    let acc = 0;
    let s = seed;
    let t = array_repeat(0u8, 64usize);
    let ix = array_repeat(0u8, 64usize);
    let out = array_repeat(0u8, 64usize);
    let r = 0u8;
    loop {
        if r < 4u8 {
            let k = 0usize;
            loop {
                if k < 64usize {
                    s = next(s);
                    let _ = array_replace(&mut t, k, wrap<u64, u8>(shr_proved(s, 56u64)));
                    k = k +% 1usize
                } else { break }
            };
            let tv = array_view(&t);
            let t64 = simd_load<Simd[64] u8>[p](tv, 0usize);
            let t16 = simd_load<Simd[16] u8>[p](tv, 0usize);
            // Block `q` holds each of the bytes `64q..64q + 64` once, spread by an odd step.
            let q = 0u8;
            loop {
                if q < 4u8 {
                    let k = 0usize;
                    loop {
                        if k < 64usize {
                            let x = (wrap<usize, u8>(k) +% q *% 64u8) *% 77u8 +% r;
                            let _ = array_replace(&mut ix, k, x);
                            k = k +% 1usize
                        } else { break }
                    };
                    let iv = array_view(&ix);
                    let v64 = simd_load<Simd[64] u8>[p](iv, 0usize);
                    simd_store[p](array_view_mut(&mut out), 0usize, look64[i](v64, t16));
                    acc = checked[p](acc, &ix, &t, true, &out);
                    simd_store[p](array_view_mut(&mut out), 0usize, chunk64[i](v64, t64));
                    acc = checked[p](acc, &ix, &t, false, &out);
                    let h = 0usize;
                    loop {
                        if h < 64usize {
                            let v32 = simd_load<Simd[32] u8>[p](array_view(&ix), h);
                            simd_store[p](array_view_mut(&mut out), h, look32[i](v32, t16));
                            h = h +% 32usize
                        } else { break }
                    };
                    acc = checked[p](acc, &ix, &t, true, &out);
                    let h = 0usize;
                    loop {
                        if h < 64usize {
                            let v32 = simd_load<Simd[32] u8>[p](array_view(&ix), h);
                            let tc = simd_load<Simd[32] u8>[p](array_view(&t), h);
                            simd_store[p](array_view_mut(&mut out), h, chunk32[i](v32, tc));
                            h = h +% 32usize
                        } else { break }
                    };
                    acc = checked[p](acc, &ix, &t, false, &out);
                    let h = 0usize;
                    loop {
                        if h < 64usize {
                            let v16 = simd_load<Simd[16] u8>[p](array_view(&ix), h);
                            simd_store[p](array_view_mut(&mut out), h, look16[i](v16, t16));
                            h = h +% 16usize
                        } else { break }
                    };
                    acc = checked[p](acc, &ix, &t, true, &out);
                    q = q +% 1u8
                } else { break }
            };
            r = r +% 1u8
        } else { break }
    };
    acc
}

fn main[p: Panic]() -> Int {
    let seed = if coin() { 7u64 } else { 12345u64 };
    with i = Widest() { check[i, p](seed) }
}
