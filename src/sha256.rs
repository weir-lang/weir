//! SHA-256 (FIPS 180-4), the hash a lockfile pins a fetched tree by (decision 4104): a stable,
//! collision-resistant digest the crate computes itself, as it takes no dependency.

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// A running SHA-256: `update` with bytes, then `hex` for the digest.
pub struct Sha256 {
    state: [u32; 8],
    block: [u8; 64],
    filled: usize,
    len: u64,
}

impl Default for Sha256 {
    fn default() -> Self {
        Sha256 {
            state: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
                0x5be0cd19,
            ],
            block: [0; 64],
            filled: 0,
            len: 0,
        }
    }
}

impl Sha256 {
    /// Adds `bytes`: whole blocks are compressed straight from them, the rest kept until a
    /// block fills.
    pub fn update(&mut self, mut bytes: &[u8]) {
        self.len = self.len.wrapping_add(bytes.len() as u64);
        if self.filled > 0 {
            let n = (64 - self.filled).min(bytes.len());
            self.block[self.filled..self.filled + n].copy_from_slice(&bytes[..n]);
            self.filled += n;
            bytes = &bytes[n..];
            if self.filled < 64 {
                return;
            }
            compress_blocks(&mut self.state, std::slice::from_ref(&self.block));
            self.filled = 0;
        }
        let (blocks, rest) = bytes.as_chunks::<64>();
        if !blocks.is_empty() {
            compress_blocks(&mut self.state, blocks);
        }
        self.block[..rest.len()].copy_from_slice(rest);
        self.filled = rest.len();
    }

    /// The digest as 64 lowercase hex digits.
    pub fn hex(mut self) -> String {
        let bits = self.len.wrapping_mul(8);
        self.update(&[0x80]);
        while self.filled != 56 {
            self.update(&[0]);
        }
        self.update(&bits.to_be_bytes());
        self.state.iter().map(|w| format!("{w:08x}")).collect()
    }
}

/// Compresses `blocks` into `state` in order: with the CPU's SHA extensions where it has them
/// (`shani`), each block by `compress` otherwise. The two compute the same function.
fn compress_blocks(state: &mut [u32; 8], blocks: &[[u8; 64]]) {
    #[cfg(target_arch = "x86_64")]
    if shani::available() {
        // SAFETY: `available` found the target features `shani::compress` is compiled with.
        unsafe { shani::compress(state, blocks) };
        return;
    }
    for block in blocks {
        compress(state, block);
    }
}

/// SHA-256's block function by the x86 SHA extensions (`sha256rnds2`, `sha256msg1`,
/// `sha256msg2`): the state held as the ABEF and CDGH halves those instructions take, four
/// rounds a step, the message schedule four words at a time.
#[cfg(target_arch = "x86_64")]
mod shani {
    use std::arch::x86_64::*;

    /// Whether this CPU has the SHA extensions and the SSE levels `compress` uses.
    pub(super) fn available() -> bool {
        std::arch::is_x86_feature_detected!("sha")
            && std::arch::is_x86_feature_detected!("sse4.1")
            && std::arch::is_x86_feature_detected!("ssse3")
    }

    /// Words `w[i-16..i]` in four vectors to the next four, `w[i..i+4]`.
    #[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
    fn schedule(w0: __m128i, w1: __m128i, w2: __m128i, w3: __m128i) -> __m128i {
        let t = _mm_add_epi32(_mm_sha256msg1_epu32(w0, w1), _mm_alignr_epi8(w3, w2, 4));
        _mm_sha256msg2_epu32(t, w3)
    }

    /// Four rounds with message words `w` and round constants `K[4i..4i+4]`.
    #[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
    fn rounds(abef: &mut __m128i, cdgh: &mut __m128i, w: __m128i, i: usize) {
        let k = super::K[4 * i..4 * i + 4].as_chunks::<4>().0[0];
        let k = _mm_set_epi32(k[3] as i32, k[2] as i32, k[1] as i32, k[0] as i32);
        let t = _mm_add_epi32(w, k);
        *cdgh = _mm_sha256rnds2_epu32(*cdgh, *abef, t);
        *abef = _mm_sha256rnds2_epu32(*abef, *cdgh, _mm_shuffle_epi32(t, 0x0E));
    }

    /// # Safety
    /// The CPU has the target features enabled here (`available`).
    #[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
    pub(super) unsafe fn compress(state: &mut [u32; 8], blocks: &[[u8; 64]]) {
        // Each 32-bit word of a block is big-endian.
        let swap = _mm_set_epi64x(0x0c0d_0e0f_0809_0a0b, 0x0405_0607_0001_0203);
        let word = |b: &[u8; 64], j: usize| {
            let lane = b[16 * j..16 * j + 16].as_chunks::<16>().0[0];
            _mm_shuffle_epi8(
                _mm_set_epi64x(
                    i64::from_le_bytes(lane[8..].try_into().expect("eight bytes")),
                    i64::from_le_bytes(lane[..8].try_into().expect("eight bytes")),
                ),
                swap,
            )
        };
        let lo = |s: &[u32], k: usize| (s[k] as i64) | ((s[k + 1] as i64) << 32);
        let dcba = _mm_set_epi64x(lo(state, 2), lo(state, 0));
        let hgfe = _mm_set_epi64x(lo(state, 6), lo(state, 4));
        let cdab = _mm_shuffle_epi32(dcba, 0xb1);
        let efgh = _mm_shuffle_epi32(hgfe, 0x1b);
        let mut abef = _mm_alignr_epi8(cdab, efgh, 8);
        let mut cdgh = _mm_blend_epi16(efgh, cdab, 0xf0);
        for b in blocks {
            let (abef0, cdgh0) = (abef, cdgh);
            let mut w = [word(b, 0), word(b, 1), word(b, 2), word(b, 3)];
            for (i, &wi) in w.iter().enumerate() {
                rounds(&mut abef, &mut cdgh, wi, i);
            }
            for i in 4..16 {
                let next = schedule(w[i % 4], w[(i + 1) % 4], w[(i + 2) % 4], w[(i + 3) % 4]);
                w[i % 4] = next;
                rounds(&mut abef, &mut cdgh, next, i);
            }
            abef = _mm_add_epi32(abef, abef0);
            cdgh = _mm_add_epi32(cdgh, cdgh0);
        }
        let feba = _mm_shuffle_epi32(abef, 0x1b);
        let dchg = _mm_shuffle_epi32(cdgh, 0xb1);
        let dcba = _mm_blend_epi16(feba, dchg, 0xf0);
        let hgef = _mm_alignr_epi8(dchg, feba, 8);
        let mut out = [0u32; 8];
        for (k, v) in [dcba, hgef].into_iter().enumerate() {
            out[4 * k] = _mm_cvtsi128_si32(v) as u32;
            out[4 * k + 1] = _mm_extract_epi32(v, 1) as u32;
            out[4 * k + 2] = _mm_extract_epi32(v, 2) as u32;
            out[4 * k + 3] = _mm_extract_epi32(v, 3) as u32;
        }
        *state = out;
    }
}

fn compress(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut w = [0u32; 64];
    for (i, word) in block.as_chunks::<4>().0.iter().enumerate() {
        w[i] = u32::from_be_bytes(*word);
    }
    for i in 16..64 {
        let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
        let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
        w[i] = (w[i - 16].wrapping_add(s0))
            .wrapping_add(w[i - 7])
            .wrapping_add(s1);
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for i in 0..64 {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ (!e & g);
        let t1 = (h.wrapping_add(s1))
            .wrapping_add(ch)
            .wrapping_add(K[i])
            .wrapping_add(w[i]);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }
    for (s, v) in state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
        *s = s.wrapping_add(v);
    }
}

#[cfg(test)]
#[test]
fn sha256_matches_the_fips_vectors() {
    let hex = |parts: &[&[u8]]| {
        let mut h = Sha256::default();
        parts.iter().for_each(|p| h.update(p));
        h.hex()
    };
    assert_eq!(
        hex(&[&b""[..]]),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        hex(&[&b"abc"[..]]),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    let two: &[u8] = b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
    assert_eq!(
        hex(&[two]),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
    // Split across calls, the digest is the same.
    assert_eq!(hex(&[&two[..3], &two[3..50], &two[50..]]), hex(&[two]));
    let million = vec![b'a'; 1_000_000];
    assert_eq!(
        hex(&[&million[..]]),
        "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
    );
}

/// The block function this CPU runs (`compress_blocks`, by the SHA extensions where it has
/// them) agrees with the portable one over runs of drawn blocks, from drawn states.
#[cfg(test)]
#[test]
fn sha256_block_functions_agree() {
    let mut x: u64 = 0x9e37_79b9_7f4a_7c15;
    let mut next = || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x
    };
    for n in 0..40 {
        let blocks: Vec<[u8; 64]> = (0..n % 5 + 1)
            .map(|_| std::array::from_fn(|_| next() as u8))
            .collect();
        let start: [u32; 8] = std::array::from_fn(|_| next() as u32);
        let (mut fast, mut slow) = (start, start);
        compress_blocks(&mut fast, &blocks);
        blocks.iter().for_each(|b| compress(&mut slow, b));
        assert_eq!(fast, slow, "{n} blocks");
    }
}
