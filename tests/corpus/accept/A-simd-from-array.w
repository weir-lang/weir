// corpus.md §5.W.22 A-simd-from-array ✅ W-Type: `simd_from_array(a)` is the `Simd[n] T` whose lane `k` is element `k` of the `Array[n] T` `a`, and `simd_to_array(v)` the reverse, at integer and float lanes; the vector is a copy, so writing the array after leaves it as it was (decision 7422)
// A literal `u8` table, a local `i64` array written after its vector was made, and `f32` lanes doubled and turned back into an array: every one of the 11 checks holds, in the interpreter and natively (a vector load of the array's storage, a store into a fresh one).
//~ OUTCOME value 11
//~ EVERY value 11
fn one(ok: Bool) -> Int { if ok { 1 } else { 0 } }

fn main() -> Int {
    let t = simd_from_array([16u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 8u8, 12u8, 1u8, 2u8, 9u8, 0u8, 255u8]);
    let w = [7i64, 0i64 -% 9i64];
    let v = simd_from_array(w);
    let r = array_replace(&mut w, 0usize, 100i64);
    let f = simd_from_array([1.5f32, fneg(2.25f32), 3.0f32, 0.5f32]);
    let back = simd_to_array(fadd(f, f));
    let bytes = simd_to_array(t);
    one(simd_lane(t, 0usize) == 16u8)
        +% one(simd_lane(t, 10usize) == 12u8)
        +% one(simd_lane(t, 15usize) == 255u8)
        +% one(simd_lane(v, 0usize) == 7i64)
        +% one(simd_lane(v, 1usize) == 0i64 -% 9i64)
        +% one(array_get(&w, 0usize) == 100i64)
        +% one(r == 7i64)
        +% one(array_get(&back, 1usize) == fneg(4.5f32))
        +% one(array_get(&back, 3usize) == 1.0f32)
        +% one(array_get(&bytes, 9usize) == 8u8)
        +% one(array_get(&bytes, 15usize) == 255u8)
}
