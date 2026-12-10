// text_fmt: Rust's `String` and `write!` against bench/kernels/text_fmt/text_fmt.weir.
use std::fmt::Write;

const ITEMS: i64 = 200000;
const ROUNDS: i64 = 20;

fn main() {
    let mut checksum: i64 = 0;
    let mut x: i64 = 1;
    let mut s = String::new();
    for _ in 0..ROUNDS {
        s.clear();
        for _ in 0..ITEMS {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let v = x >> 20;
            s.push_str("k=");
            write!(s, "{v}").unwrap();
            s.push_str(", ");
        }
        let n = s.len();
        let mid = i64::from(s.as_bytes()[n / 2]);
        checksum = checksum.wrapping_add(n as i64).wrapping_add(mid);
    }
    println!("outcome: value {checksum}");
}
