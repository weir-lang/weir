// corpus.md §5.S.2 A-loan-result-shared-source-borrowed-beside ✅ value 7: a call's result `b = mk(&mut n, &mut m, &k)` holds three top loans, two exclusive; `s = &k` is taken while `b` is live, then `n` is written through `b`, `*s` read and `b` read after
// The result's own loan refines only its exclusive top loans, `&mut n` and `&mut m` (decision 7354's `result_sources`): the shared `&k` it holds lends no place of its own, so the shared borrow `&k` ends nothing the result writes through. A draft that refined all three made `&k` end `b`'s exclusive loan and refused this program (spikes/r7100-loan/audit/loan/two-mut-shared-holder-precision.w; decision 7363). The result is an owned struct: before decision 7711 it was an `Rc` written through `w = &b`, a write through an `&mut` past a handle, now W-Type.
//~ OUTCOME value 7
struct S4: forget { r: &mut Int, q: &mut Int, c: &Int }
fn mk(r: &mut Int, q: &mut Int, c: &Int) -> S4 { S4 { r: r, q: q, c: c } }
fn main() -> Int {
    let n = 0;
    let m = 0;
    let k = 7;
    let b = mk(&mut n, &mut m, &k);
    let s = &k;
    *b.r = 5;
    let x = *s;
    x +% *b.r -% 5
}
