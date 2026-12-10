// The workload every binary of bench/tree runs, the same as `tree_safe.weir`'s and
// `tree_fast.weir`'s `main`: arguments `<log2 n> <dist> <mode> <ops>`, the checksum on stdout as
// `outcome: value <c>` (what `WEIR_RT=--report` makes a Weir binary print). bench/tree/README.md
// says what each mode does; run.sh subtracts one mode's counts from the next's.

pub trait OrderedMap {
    fn load(keys: &[u64]) -> Self;
    fn get(&self, k: u64) -> Option<u64>;
    fn insert(&mut self, k: u64, v: u64);
    fn scan(&self, from: u64, n: usize) -> u64;
    fn count(&self) -> u64;
}

pub struct Rng(u64);

impl Rng {
    // splitmix64.
    #[inline(always)]
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

// A key index drawn from an approximate Zipf(1) over ranks: a power-of-two bucket `e` uniform in
// `0..lg`, a rank uniform in the bucket, the rank scattered over the key column.
#[inline(always)]
fn zipf(r: &mut Rng, lg: u64, mask: u64) -> usize {
    let e = r.next() % lg;
    let base = 1u64 << e;
    let rank = base + (r.next() & (base - 1)) - 1;
    (rank.wrapping_mul(0x9E37_79B9_7F4A_7C15) & mask) as usize
}

fn arg(i: usize) -> u64 {
    std::env::args().nth(i).and_then(|s| s.parse().ok()).expect("usage: <log2 n> <dist 0|1> <mode 0..5> <ops>")
}

pub fn run<M: OrderedMap>() {
    let lg = arg(1);
    let dist = arg(2);
    let mode = arg(3);
    let ops = arg(4);
    let n = 1usize << lg;
    let mask = (n as u64) - 1;
    let mut r = Rng(lg * 7 + dist);
    let mut keys: Vec<u64> = Vec::with_capacity(n);
    let mut k = 0u64;
    for i in 0..n {
        if dist == 0 {
            k = 2 * i as u64;
        } else {
            k += 2 + 2 * (r.next() & 1023);
        }
        keys.push(k);
    }
    let mut sum = keys[n - 1] ^ keys[n / 2];
    if mode == 0 {
        println!("outcome: value {}", sum as i64);
        return;
    }
    let mut t = M::load(&keys);
    sum = sum.wrapping_add(t.count());
    match mode {
        2 => {
            for _ in 0..ops {
                let k = keys[(r.next() & mask) as usize];
                sum = sum.wrapping_add(t.get(k).unwrap_or(7));
            }
        }
        3 => {
            for _ in 0..ops {
                let k = keys[(r.next() & mask) as usize] + 1;
                t.insert(k, k ^ 0x5555);
            }
            sum = sum.wrapping_add(t.count());
        }
        4 => {
            for _ in 0..ops {
                let k = keys[(r.next() & mask) as usize];
                sum = sum.wrapping_add(t.scan(k, 100));
            }
        }
        5 => {
            for _ in 0..ops {
                let j = zipf(&mut r, lg, mask);
                if r.next() % 100 < 5 {
                    let k = keys[j] + 1;
                    t.insert(k, k ^ 0x5555);
                } else {
                    sum = sum.wrapping_add(t.get(keys[j]).unwrap_or(7));
                }
            }
            sum = sum.wrapping_add(t.count());
        }
        _ => {}
    }
    println!("outcome: value {}", sum as i64);
}
