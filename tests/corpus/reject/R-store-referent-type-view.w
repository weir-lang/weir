// corpus.md §5.K.184 R-store-referent-type-view ❌ R-Store clause 4: the boundary of A-store-referent-type-apart, a view of an array field
// A `Slice` of bytes may point into the inline `Array` of them.
//~ ERROR R-Store @10
//~ UNCHECKED violation borrow-liveness
struct Arr: forget { a: Array[2] u8 }
struct P: forget { src: &Slice u8, n: Int }
fn touch(p: &mut P, t: &Arr) -> Unit { (*p).src = array_view(&(*t).a); }
fn go(p: &mut P) -> Unit {
    let t = Arr { a: array_repeat(4u8, 2) };
    touch(p, &t);
}
fn main[pa: Panic]() -> Int {
    let z: Array[2] u8 = array_repeat(1u8, 2);
    let p = P { src: array_view(&z), n: 0 };
    go(&mut p);
    wrap<u8, Int>(byte_at[pa](p.src, 0usize))
}
