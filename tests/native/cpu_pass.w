// CPU features natively (`cpu.rs`, systems.md §18.4): which values cross a Weir call in memory
// once a program has an instance compiled with a feature its target lacks (those whose IR type
// holds a vector: a `Simd` field, an alignment raised past 8, an enum's payload of vectors), and
// the features of instances given overlapping tokens, directly, through a handler's Δ_inst and
// through an installation inside an instance that already has the feature.
struct V: forget copy { v: Simd[2] u64, n: Int }
struct A: forget copy align(16) { a: Int, b: Int }
struct P: forget copy { a: Int, b: Int }
struct B: forget copy { a: u8, b: u8 }
enum E: forget copy { EX(Simd[2] u64), EN }
enum F: forget copy { FX(Int), FN }
enum G: forget copy { GX(u8), GN }
effect Count { tail op below(k: Int) -> Int; }
fn wide[t: Avx2](v: V, a: A, p: P, b: B, e: E, f: F, g: G) -> Int {
    let x = match e { EX(w) => sat<u64, Int>(simd_reduce_add(w)), EN => 0 };
    let y = match f { FX(i) => i, FN => 0 };
    let z = match g { GX(u) => from<u8, Int>(u), GN => 0 };
    sat<u64, Int>(simd_reduce_add(v.v)) +% v.n +% a.a +% a.b +% p.a +% p.b
        +% from<u8, Int>(b.a) +% from<u8, Int>(b.b) +% x +% y +% z
}
fn sse[s: Sse42](k: Int) -> Int { k +% 1 }
fn two[a: Avx2, s: Sse42](k: Int) -> Int { sse[s](k) +% sse[a](k) }
handler Both[a: Avx2, s: Sse42] for Count { tail below(k: Int) { two[a, s](k) } }
fn run[c: Count](k: Int) -> Int { c.below(k) }
fn again[cpu: Cpu, a: Avx2](k: Int) -> Int {
    with s = HasSse42[cpu]() { two[a, s](k) }
}
fn main[cpu: Cpu]() -> Int {
    let k = if coin() { 2 } else { 1 };
    if cpu.avx2() {
        with t = HasAvx2[cpu]() {
            with s = HasSse42[cpu]() {
                let v = V { v: simd_splat<Simd[2] u64>(3u64), n: k };
                let e = if coin() { EX(simd_splat<Simd[2] u64>(4u64)) } else { EN };
                let w = wide[t](v, A { a: k, b: 5 }, P { a: 6, b: k }, B { a: 7u8, b: 8u8 }, e, FX(k), GX(9u8));
                with c = Both[t, s]() { w +% run[c](k) +% again[cpu, t](k) }
            }
        }
    } else {
        0
    }
}
