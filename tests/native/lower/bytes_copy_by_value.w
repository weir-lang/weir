// An `Array[n] u8` is `copy`: one local used by value as an argument twice, a struct field, a
// result, out of a box twice and out of a pool node, and read before a later operand writes it,
// leaves every copy its own bytes; the box is freed once.
// Replaces tests/native.rs `bytes_copy_by_value_differential`.
struct K: forget copy { tag: u8, key: Array[4] u8 }
struct N: forget { b: Array[4] u8 }
fn first(a: Array[4] u8) -> Int { from<u8, Int>(byte_at(array_view(&a), 0usize)) }
fn mk(v: u8) -> Array[4] u8 { let b: Array[4] u8 = array_repeat(0u8, 4); byte_set(array_view_mut(&mut b), 0usize, v); b }
fn pick(c: Bool, a: Array[4] u8, b: Array[4] u8) -> Array[4] u8 { if c { a } else { b } }
fn poke(b: &mut Array[4] u8) -> Unit { byte_set(array_view_mut(b), 0usize, 9u8) }
fn both(a: Array[4] u8, u: Unit) -> Int { first(a) }
fn main[al: Alloc, pa: Panic]() -> Int {
    let a = mk(1u8);
    let b = mk(2u8);
    let x = pick(true, a, b);
    let y = pick(false, a, b);
    let k = K { tag: 1u8, key: a };
    let j = k;
    byte_set(array_view_mut(&mut j.key), 0usize, 3u8);
    let nx = new[al] N { b: b };
    let e: Array[4] u8 = (*nx).b;
    let f: Array[4] u8 = (*nx).b;
    destroy nx;
    let p = pool[al]();
    let g = gen_new(p, a);
    let c: Array[4] u8 = gen_get[pa](g);
    destroy p;
    let o = both(b, poke(&mut b));
    first(x) +% first(y) *% 10 +% first(k.key) *% 100 +% first(j.key) *% 1000 +% (first(e) +% first(f)) *% 10000 +% first(c) *% 100000 +% o *% 1000000 +% first(b) *% 10000000
}

//> outcome: value 92143121
//> trace:
