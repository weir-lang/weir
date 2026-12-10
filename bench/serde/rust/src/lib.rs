// The Rust twins of bench/serde/*.weir: json-benchmark's struct trees (`canada`, `citm_catalog`,
// `twitter`, ported verbatim) under serde_json, simd-json, sonic-rs and bincode 1.3, and the loop
// each binary runs.
#[macro_use]
pub mod enums;

pub mod canada;
pub mod citm_catalog;
pub mod color;
pub mod empty;
pub mod prim_str;
pub mod twitter;

use serde::Serialize;
use serde::de::DeserializeOwned;
use std::process::ExitCode;

// A digest of `b` that ignores its bytes' order (a map's entries come out in another order on the
// Weir side, whose `HashMap` is not sorted): its length, then the sum of its bytes.
pub fn fold(b: &[u8]) -> i64 {
    let mut s = (b.len() as i64).wrapping_mul(1000003);
    for &x in b {
        s = s.wrapping_add(i64::from(x));
    }
    s
}

/// The JSON library an op runs: serde_json (`json-decode`, `json-encode`), simd-json (`…-simdjson`)
/// or sonic-rs (`…-sonic`), each through its serde entry points into the same structs.
#[derive(Clone, Copy)]
enum Lib {
    SerdeJson,
    SimdJson,
    Sonic,
}

fn fail(e: impl std::fmt::Display) -> ! {
    eprintln!("decode error: {e}");
    std::process::exit(2)
}

/// One JSON decode of `doc` by `lib`. simd-json parses in place, so `simd_json::serde::from_slice`
/// takes `&mut [u8]`: each call copies `doc` into `buf` (reused, so no allocation after the first
/// round), and that copy is part of every simd-json decode round measured.
fn decode<T: DeserializeOwned>(lib: Lib, doc: &[u8], buf: &mut Vec<u8>) -> T {
    match lib {
        Lib::SerdeJson => serde_json::from_slice(doc).unwrap_or_else(|e| fail(e)),
        Lib::SimdJson => {
            buf.clear();
            buf.extend_from_slice(doc);
            simd_json::serde::from_slice(buf).unwrap_or_else(|e| fail(e))
        }
        Lib::Sonic => sonic_rs::from_slice(doc).unwrap_or_else(|e| fail(e)),
    }
}

fn encode<T: Serialize>(lib: Lib, v: &T) -> Vec<u8> {
    match lib {
        Lib::SerdeJson => serde_json::to_vec(v).unwrap(),
        Lib::SimdJson => simd_json::to_vec(v).unwrap(),
        Lib::Sonic => sonic_rs::to_vec(v).unwrap(),
    }
}

/// `<op> <n> <input.json> [<out>]`, the Weir twin's arguments: `n` rounds of `op` over one
/// in-memory document, then `outcome: value <x>`, where `x` adds `probe` of each value decoded
/// (or each output's length) to `fold` of the last output (a decode's: the value's bincode).
/// `json-decode`/`json-encode` run serde_json, `json-decode-simdjson`/`json-encode-simdjson`
/// simd-json and `json-decode-sonic`/`json-encode-sonic` sonic-rs; an encode op's setup decode is
/// serde_json's. `json-write` (`-simdjson`, `-sonic`) and `bin-write` write that library's
/// `to_vec` or `bincode::serialize` of the decoded document to `out`.
pub fn run<T: Serialize + DeserializeOwned>(probe: fn(&T) -> i64) -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (op, n, path) = match &args[..] {
        [op, n, path, ..] => (op.as_str(), n.parse::<i64>().unwrap(), path),
        _ => {
            eprintln!(
                "usage: <json-decode[-simdjson|-sonic]|json-encode[-simdjson|-sonic]|bin-encode|bin-decode|json-write|bin-write> <n> <input> [<out>]"
            );
            return ExitCode::from(2);
        }
    };
    let (op, lib) = if let Some(o) = op.strip_suffix("-simdjson") {
        (o, Lib::SimdJson)
    } else if let Some(o) = op.strip_suffix("-sonic") {
        (o, Lib::Sonic)
    } else {
        (op, Lib::SerdeJson)
    };
    let doc = std::fs::read(path).unwrap();
    let mut buf = Vec::new();
    let mut acc: i64 = 0;
    let last: Vec<u8> = match (op, lib) {
        ("json-decode", _) => {
            for _ in 1..n {
                acc = acc.wrapping_add(probe(&decode::<T>(lib, &doc, &mut buf)));
            }
            let v = decode::<T>(lib, &doc, &mut buf);
            acc = acc.wrapping_add(probe(&v));
            bincode::serialize(&v).unwrap()
        }
        ("json-encode", _) => {
            let v = decode::<T>(Lib::SerdeJson, &doc, &mut buf);
            let mut out = Vec::new();
            for _ in 0..n {
                out = encode(lib, &v);
                acc = acc.wrapping_add(out.len() as i64);
            }
            out
        }
        ("bin-encode", Lib::SerdeJson) => {
            let v = decode::<T>(lib, &doc, &mut buf);
            let mut out = Vec::new();
            for _ in 0..n {
                out = bincode::serialize(&v).unwrap();
                acc = acc.wrapping_add(out.len() as i64);
            }
            out
        }
        ("bin-decode", Lib::SerdeJson) => {
            let b = bincode::serialize(&decode::<T>(lib, &doc, &mut buf)).unwrap();
            for _ in 1..n {
                acc = acc.wrapping_add(probe(&bincode::deserialize::<T>(&b).unwrap()));
            }
            let v = bincode::deserialize::<T>(&b).unwrap();
            acc = acc.wrapping_add(probe(&v));
            bincode::serialize(&v).unwrap()
        }
        ("json-write", _) | ("bin-write", Lib::SerdeJson) => {
            let v = decode::<T>(Lib::SerdeJson, &doc, &mut buf);
            let out = if op == "json-write" {
                encode(lib, &v)
            } else {
                bincode::serialize(&v).unwrap()
            };
            std::fs::write(&args[3], &out).unwrap();
            out
        }
        _ => {
            eprintln!("unknown op {}", args[0]);
            return ExitCode::from(2);
        }
    };
    println!("outcome: value {}", acc.wrapping_add(fold(&last)));
    ExitCode::SUCCESS
}
