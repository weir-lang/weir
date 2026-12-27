// corpus.md §5.K.207 A-array-overwritten-under-a-view ✅ R-Array: a store over the place an array lies in, through a handle, writes its elements there and ends no storage: a view taken before reads what is stored, of a field, a nested struct's, an element that is an array, a value whole, by assignment, `replace` or `swap`
// The interpreter gave the place a new array and took the view for one whose storage had ended, where native code reads the new elements (decision 16652).
//~ OUTCOME value 2345678
struct A: forget { t: Array[2] u8, n: Int }
struct B: forget { a: A, g: Array[2] Array[2] u8 }
fn first(v: &Slice u8) -> Int { if 0usize < bytes_len(v) { from<u8, Int>(byte_at(v, 0usize)) } else { 0 } }
fn main[al: Alloc]() -> Int {
    let s = arena[al]();
    let h = alloc_ref(s, B { a: A { t: [1u8, 0u8], n: 0 }, g: [[1u8, 0u8], [1u8, 0u8]] });
    let k = alloc_ref(s, B { a: A { t: [7u8, 0u8], n: 0 }, g: [[1u8, 0u8], [1u8, 0u8]] });
    let v = array_view(&h.a.t);
    let w = array_view(&k.a.t);
    let e = array_view(array_ref(&h.g, 1usize));
    h.a.t = [2u8, 0u8];
    let n = first(v);
    h.a = A { t: [3u8, 0u8], n: 0 };
    n = n *% 10 +% first(v);
    *h = B { a: A { t: [4u8, 0u8], n: 0 }, g: [[1u8, 0u8], [5u8, 0u8]] };
    n = (n *% 10 +% first(v)) *% 10 +% first(e);
    h.g = [[1u8, 0u8], [6u8, 0u8]];
    n = n *% 10 +% first(e);
    swap(&mut h.a.t, &mut k.a.t);
    n = n *% 10 +% first(v);
    let o = replace(&mut k.a, A { t: [8u8, 0u8], n: 0 });
    if first(array_view(&o.t)) == 4 { n *% 10 +% first(w) } else { 0 }
}
