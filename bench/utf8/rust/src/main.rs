//! The Rust twin of `bench/utf8/utf8.weir`: `utf8_bench <lib> <class> <len> <rounds>`, `lib`
//! one of `std` (`std::str::from_utf8`), `compat` (`simdutf8::compat::from_utf8`, which reports
//! where the valid prefix ends, as `utf8_prefix` does) and `basic` (`simdutf8::basic`, which
//! says only whether), or `none` (the length: the round loop alone). Prints the sum of the valid
//! prefixes.

use std::hint::black_box;

fn text(class: u32, len: usize) -> Vec<u8> {
    let mut t = Vec::with_capacity(len);
    let w = class as usize + 1;
    let mut k = 0u32;
    while t.len() + w <= len {
        let c = match class {
            0 => 97 + k % 26,
            1 => 192 + k % 64,
            2 => 19968 + k % 20000,
            _ => 128512 + k % 80,
        };
        let mut buf = [0u8; 4];
        t.extend_from_slice(char::from_u32(c).unwrap().encode_utf8(&mut buf).as_bytes());
        k += 1;
    }
    t.resize(len, b'a');
    t
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let (lib, class, len, rounds) = (
        a[0].as_str(),
        a[1].parse::<u32>().unwrap(),
        a[2].parse::<usize>().unwrap(),
        a[3].parse::<usize>().unwrap(),
    );
    let one = text(class, len);
    let two = [one.as_slice(), one.as_slice()].concat();
    let mut sum = 0usize;
    for k in 0..rounds {
        let o = if k % 2 == 0 { 0 } else { len };
        let s = black_box(&two[o..o + len]);
        sum += match lib {
            "std" => match std::str::from_utf8(s) {
                Ok(_) => len,
                Err(e) => e.valid_up_to(),
            },
            "compat" => match simdutf8::compat::from_utf8(s) {
                Ok(_) => len,
                Err(e) => e.valid_up_to(),
            },
            "none" => s.len(),
            _ => match simdutf8::basic::from_utf8(s) {
                Ok(_) => len,
                Err(_) => 0,
            },
        };
    }
    println!("{sum}");
}
