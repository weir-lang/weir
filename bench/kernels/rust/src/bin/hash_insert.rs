// hash_insert: open-addressing hash set of u64 keys, linear probing over a 2^20-slot
// table (0 = empty). Each round fills a fresh table with 700000 LCG-generated keys,
// counts fresh insertions and folds the slots into a wrapping checksum. The insert loop
// is the hot path; indexing is bounds-checked, as in the Weir kernel.
// Weir twin: bench/kernels/hash_insert/hash_insert.weir.

const CAP: usize = 1 << 20;
const KEYS: u64 = 700_000;
const ROUNDS: u64 = 60;

fn insert(t: &mut [u64], key: u64) -> bool {
    let mut h = (key.wrapping_mul(11_400_714_819_323_198_485) % (CAP as u64)) as usize;
    loop {
        let cur = t[h];
        if cur == 0 {
            t[h] = key;
            return true;
        } else if cur == key {
            return false;
        } else {
            h += 1;
            if h == CAP {
                h = 0;
            }
        }
    }
}

fn main() {
    let mut checksum: i64 = 0;
    for r in 0..ROUNDS {
        let mut x: u64 = r.wrapping_add(1);
        // Filled by pushes, as the Weir kernel does (no calloc'd zero pages).
        let mut t: Vec<u64> = Vec::with_capacity(CAP);
        for _ in 0..CAP {
            t.push(0);
        }
        let mut inserted: i64 = 0;
        for _ in 0..KEYS {
            x = x
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            let key = (x % 4_294_967_291) + 1;
            if insert(&mut t, key) {
                inserted = inserted.wrapping_add(1);
            }
        }
        let mut slots: i64 = 0;
        for s in &t {
            slots = slots.wrapping_add(*s as i64);
        }
        checksum = checksum.wrapping_add(inserted).wrapping_add(slots);
    }
    println!("outcome: value {checksum}");
}
