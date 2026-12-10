// byte_hist: a 64 KiB buffer of LCG bytes, scanned 2000 times; each pass counts every byte in
// a 256-slot histogram and folds it into a wrapping checksum. Indexing is bounds-checked, as
// in the Weir kernel, whose checks its facts entail.
// Weir twin: bench/kernels/byte_hist/byte_hist.weir.

const LEN: usize = 65536;
const ROUNDS: u64 = 2000;

fn scan(buf: &[u8], hist: &mut [u32; 256]) -> u64 {
    let mut s: u64 = 0;
    let mut i = 0;
    while i < buf.len() {
        let b = buf[i];
        let k = usize::from(b);
        hist[k] = hist[k].wrapping_add(1);
        s = s.wrapping_mul(31).wrapping_add(u64::from(b));
        i += 1;
    }
    s
}

fn main() {
    let mut buf = [0u8; LEN];
    let mut x: u64 = 1;
    for b in buf.iter_mut() {
        x = x
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        *b = (x >> 56) as u8;
    }
    let mut hist = [0u32; 256];
    let mut t: u64 = 0;
    for _ in 0..ROUNDS {
        t = t.wrapping_add(scan(&buf, &mut hist));
    }
    t = t.wrapping_add(u64::from(hist[7]));
    println!("outcome: value {t}");
}
