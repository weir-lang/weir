// corpus.md §5.R.6 A-sys-getrandom-stream ✅ R-Sys clause 2, R-Device clause 9: `sys_run[sy](op_getrandom(&mut b))` fills every byte of `b` from the device's entropy and answers `Unit`; the simulated device's stream (core.md §4 "Device entropy") starts afresh each run and on each path and does not depend on how it is split, so draws of 3, 0 and 5 bytes are SplitMix64's first output, least significant byte first, and a draw of 8 its second
// `a` then `b` hold 0xE220A8397B1DCDAF's bytes from the least significant, `c` is 0x6E789E6AA1B965F4: the five checks hold.
//~ OUTCOMES value 5
fn one(ok: Bool) -> Int {
    if ok { 1 } else { 0 }
}

fn main[sy: Sys]() -> Int {
    let a: Bytes[3] = bytes_new(3);
    let e: Bytes[0] = bytes_new(0);
    let b: Bytes[5] = bytes_new(5);
    let c: Bytes[8] = bytes_new(8);
    sys_run[sy](op_getrandom(&mut a));
    sys_run[sy](op_getrandom(&mut e));
    sys_run[sy](op_getrandom(&mut b));
    sys_run[sy](op_getrandom(&mut c));
    one(load_le<u16>(&a, 0) == 52655u16)
        +% one(load_le<u8>(&a, 2) == 29u8)
        +% one(load_le<u32>(&b, 0) == 547895675u32)
        +% one(load_le<u8>(&b, 4) == 226u8)
        +% one(load_le<u64>(&c, 0) == 7960286522194355700u64)
}
