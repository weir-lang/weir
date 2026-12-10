// The Rust twin of chain.weir: the same chain over `std::ops::Range`, release arithmetic wrapping.
const ROUNDS: i64 = 200;
const N: i64 = 1000000;

fn main() {
    let mut s: i64 = 0;
    for r in 0..ROUNDS {
        let t: i64 = (0..N + r)
            .map(|x: i64| x.wrapping_mul(x))
            .filter(|x| x % 3 == 0)
            .sum();
        s = s.wrapping_add(t);
    }
    println!("outcome: value {s}");
}
