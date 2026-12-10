// corpus.md §5.Z.1 A-bytes-copy-struct-field ✅ R-Kinds: a `copy` struct may hold a `Bytes[n]` field (R-Kinds clause 1), a generic type is `copy` at a `Bytes[n]` argument (clause 5) and `Bytes[n]` satisfies a `copy` bound (R-TypeBound clause 5); each copy holds its own bytes (decision 4865)
// `j` is a copy of `k`: writing `j.key` (9) leaves `k.key` (7); `dup<Bytes[4]>` uses its `T: copy` argument twice; the `Option<Bytes[4]>` `o` is passed twice. Value `7 + 90 + 700 + 7000 + 70000` → 77797.
//~ OUTCOME value 77797
struct K: forget copy { tag: u8, key: Bytes[4] }
fn first(k: K) -> Int { from<u8, Int>(byte_at(&k.key, 0usize)) }
fn dup<T: copy forget>(x: T) -> T { let y = x; let z = x; y }
fn head(o: Option<Bytes[4]>) -> Int { match o { Some(x) => from<u8, Int>(byte_at(&x, 0usize)), None => 0 } }
fn main() -> Int {
    let k = K { tag: 1u8, key: bytes_new(4) };
    byte_set(&mut k.key, 0usize, 7u8);
    let j = k;
    byte_set(&mut j.key, 0usize, 9u8);
    let d = dup<Bytes[4]>(k.key);
    let o = Some<Bytes[4]>(d);
    first(k) +% first(j) *% 10 +% first(k) *% 100 +% head(o) *% 1000 +% head(o) *% 10000
}
