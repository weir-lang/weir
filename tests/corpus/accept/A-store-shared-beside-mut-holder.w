// corpus.md §5.L.4 A-store-shared-beside-mut-holder ✅ R-Store clause 16: a callee handed a holder of `&mut`s alone beside an `&` stores nothing of the `&` in it, since no code makes an `&mut` of a shared borrow: the two are handed on together again, in a loop
// Before decision 16443 `put`'s second call was R-Loan: the first might have left `b` in `left.s`, a `&mut Slice u8` that may point where a `&Slice u8` does.
//~ OUTCOME value 100
struct Left: forget { s: &mut Slice u8, i: usize }
fn put(left: &mut Left, b: &Slice u8) -> Unit {
    for k in 0usize..b.len {
        match byte_get(b, k) { Some(v) => { byte_put(left.s, left.i, v); left.i = left.i +% 1usize }, None => () }
    }
}
fn joined(x: &Slice u8, y: &Slice u8, to: &mut Slice u8) -> Unit {
    let left = Left { s: to, i: 0usize };
    for k in 0..2 { put(&mut left, x); put(&mut left, y) }
}
fn main() -> Int {
    let b = [0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8];
    joined(b"ab", b"cd", array_view_mut(&mut b));
    match byte_get(array_view(&b), 3usize) { Some(v) => from<u8, Int>(v), None => 0 }
}
