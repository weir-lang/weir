// corpus.md §5.K.48 R-op-result-bytes-lends-buf-state ❌ R-Loan: an op returning `&Slice u8` may lend a handler state holding a `Buf`, whose data is raw storage, so a perform that writes the state while the result is held is R-Loan
// (kills `src/check/handlers.rs:80:14: replace match guard raw(t) && raw(p) with false in same_shape`) `Buf`'s `data: Ptr[home] Int` is raw storage, which a `&Slice u8` view may point into: `same_shape` matches raw storage across its constructors, so the result may lend the state (conservative; static only).
//~ ERROR R-Loan @13
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity};
struct A: forget copy { x: Int }
effect E { tail op get() -> &Slice u8; tail op bump() -> Unit; }
handler H[fr: Free[heap]](mut a: A, v: Buf<Int>[heap], r: &Slice u8) for E {
    tail get() { self.r } tail bump() { self.a.x = self.a.x +% 1; }
    finally { let v = self.v; destroy v }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    with h = H[fr](A { x: 0 }, buf_with_capacity<Int>[al](1usize), array_view(&b)) { let p = h.get(); h.bump(); wrap<usize, Int>(bytes_len(p)) }
}
