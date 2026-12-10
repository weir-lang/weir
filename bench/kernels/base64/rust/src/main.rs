//! The Rust twin of `../base64.weir`: `<lib> <op> <size> <n>`, `lib` the crate `base64` (scalar,
//! its `general_purpose::STANDARD` engine) or `base64-simd` (`STANDARD`, AVX2 when built with
//! `-C target-cpu=native` on an AVX2 host), the same rounds over the same bytes, the same
//! outcome.
use base64::Engine;
use std::hint::black_box;

fn input(n: usize) -> Vec<u8> {
    let mut b = Vec::with_capacity(n);
    let mut x: u64 = 88172645463325252;
    for _ in 0..n {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        b.push((x >> 32) as u8);
    }
    b
}

fn fold(b: &[u8]) -> i64 {
    b.iter().fold(0i64, |s, &x| s.wrapping_add(x as i64))
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [lib, op, size, n] = args.as_slice() else {
        eprintln!("usage: <base64|base64-simd> <encode|decode> <size> <n>");
        std::process::exit(2)
    };
    let size: usize = size.parse().expect("size");
    let n: u64 = n.parse().expect("n");
    let src = input(size);
    let text = base64::engine::general_purpose::STANDARD.encode(&src);
    let mut acc: i64 = 0;
    let out: Vec<u8> = match (lib.as_str(), op.as_str()) {
        ("base64", "encode") => {
            let mut out = String::new();
            for _ in 0..n {
                out.clear();
                base64::engine::general_purpose::STANDARD.encode_string(black_box(&src), &mut out);
                acc = acc.wrapping_add(out.len() as i64);
            }
            out.into_bytes()
        }
        ("base64", "decode") => {
            let mut out = Vec::new();
            for _ in 0..n {
                out.clear();
                base64::engine::general_purpose::STANDARD
                    .decode_vec(black_box(&text), &mut out)
                    .expect("decodes");
                acc = acc.wrapping_add(out.len() as i64);
            }
            out
        }
        ("base64-simd", "encode") => {
            let mut out: Vec<u8> = Vec::new();
            for _ in 0..n {
                out.clear();
                base64_simd::STANDARD.encode_append(black_box(&src), &mut out);
                acc = acc.wrapping_add(out.len() as i64);
            }
            out
        }
        ("base64-simd", "decode") => {
            let mut out: Vec<u8> = Vec::new();
            for _ in 0..n {
                out.clear();
                base64_simd::STANDARD
                    .decode_append(black_box(&text), &mut out)
                    .expect("decodes");
                acc = acc.wrapping_add(out.len() as i64);
            }
            out
        }
        _ => {
            eprintln!("no such lib or op");
            std::process::exit(2)
        }
    };
    println!("outcome: value {}", acc.wrapping_add(fold(&out)));
}
