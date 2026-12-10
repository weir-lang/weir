// hash_map: Rust's `std::collections::HashMap<u64, u64>` with rapidhash's in-memory hasher (the
// `rapidhash` crate's `fast::RapidHasher` under `SeedableState::fixed()`, written out here for
// `u64` writes), the one `std::cmp::Hasher` is (decision 4331). Each round inserts 700000
// LCG-generated keys into a fresh map, growing it as it goes, and counts fresh insertions; the
// checksum folds the counts and the maps' lengths.
// Weir twin: bench/kernels/hash_map/hash_map.weir.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

const KEYS: u64 = 700_000;
const ROUNDS: u64 = 6;

/// rapidhash's fast in-memory hasher for word writes [rapidhash, MIT or Apache-2.0]: words gather
/// two to a 128-bit sponge; a full sponge folds into the seed as `mix(lo ^ seed, hi ^ secret)`.
struct Rapid {
    seed: u64,
    sponge: u128,
    len: u8,
}

/// rapidhash's default secret 0, and `rapidhash_seed(0)`: `SeedableState::fixed()`.
const SECRET: u64 = 0x2d35_8dcc_aa6c_78a5;
const SEED: u64 = 4_766_890_152_743_124_950;

fn mix(a: u64, b: u64) -> u64 {
    let r = u128::from(a) * u128::from(b);
    (r as u64) ^ ((r >> 64) as u64)
}

impl Default for Rapid {
    fn default() -> Rapid {
        Rapid {
            seed: SEED,
            sponge: 0,
            len: 0,
        }
    }
}

impl Hasher for Rapid {
    fn finish(&self) -> u64 {
        if self.len > 0 {
            mix(
                self.sponge as u64 ^ self.seed,
                (self.sponge >> 64) as u64 ^ SECRET,
            )
        } else {
            self.seed
        }
    }
    fn write(&mut self, _: &[u8]) {
        unreachable!("only u64 keys")
    }
    fn write_u64(&mut self, x: u64) {
        if self.len + 64 <= 128 {
            self.sponge |= u128::from(x) << self.len;
            self.len += 64;
        } else {
            self.seed = mix(
                self.sponge as u64 ^ self.seed,
                (self.sponge >> 64) as u64 ^ SECRET,
            );
            self.sponge = u128::from(x);
            self.len = 64;
        }
    }
}

fn main() {
    let mut checksum: i64 = 0;
    for r in 0..ROUNDS {
        let mut x = r + 1;
        let mut m: HashMap<u64, u64, BuildHasherDefault<Rapid>> = HashMap::default();
        let mut inserted: i64 = 0;
        for _ in 0..KEYS {
            x = x
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            let key = (x % 4_294_967_291) + 1;
            if m.insert(key, key).is_none() {
                inserted += 1;
            }
        }
        checksum = checksum.wrapping_add(inserted).wrapping_add(m.len() as i64);
    }
    println!("outcome: value {checksum}");
}
