// corpus.md §5.W.16 A-const-borrow-part ✅ W-Const clause 7: a borrow, view or element range taken through a static's borrow has no origins either, so a closure handed on returns one and handler state holds one (decision 16000)
// `Con`'s clause stores the borrow of a field of `C` and the range `[1..3]` of `T`; the closures `call` runs, which no body sees, return a field's borrow and a range. `inner` returns a field of a type that is not `copy`. Value: 7 (field) + 2 (range) + 5 (closure's field) + 1 (closure's range) + 8 (`inner`) = 23.
// --- shared setup ---
use std::slice::{range};
struct P: forget copy { n: Int, m: Int }
effect Tab { tail op row() -> Int; tail op put() -> Unit; }
handler Con(mut r: &Int, mut s: &Slice Int) for Tab {
    tail row() { let s = self.s; *self.r +% wrap<usize, Int>(s.len) }
    tail put() { let c = &C; self.r = &(*c).m; self.s = range<Int>(array_view(&T), 1usize, 3usize); }
}
fn one(f: fn() -> &Int) -> Int { let r = f(); *r }
struct In: forget { k: Int }
struct Out: forget { i: In, xs: Array[2] In }
fn inner() -> &In { &D.i }
fn len(f: fn() -> &Slice Int) -> Int { let r = f(); wrap<usize, Int>(r.len) }
// --- case ---
//~ OUTCOME value 23
const D: Out = Out { i: In { k: 8 }, xs: [In { k: 1 }, In { k: 2 }] };
const C: P = P { n: 5, m: 7 };
const T: Array[3] Int = [4, 5, 6];
fn main() -> Int {
    let z = 1;
    let kept = with t = Con(&z, array_view(&array_empty<Int>())) { t.put(); t.row() };
    let i = inner();
    kept +% (*i).k +% one(|| -> &Int { &C.n }) +% len(|| -> &Slice Int { range<Int>(array_view(&T), 0usize, 1usize) })
}
