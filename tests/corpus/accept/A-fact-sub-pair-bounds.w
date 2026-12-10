// corpus.md §5.W.1 A-fact-sub-pair-bounds ✅ R-OverflowFact, R-EntryFact: `let lo = sub_proved(j, w)` under `w > 0` gives `lo <= j - 1`, so a sliding window indexes `xs[lo]` and `out[lo + 1]` by `j < xs.len <= out.len`, and `add_proved(sub_proved(xs.len, w), 1usize)` stays within `usize`
// `j - w` relates two variables, no value of the fragment, but where it is bound the facts give `w >= 1`, so `lo <= j - 1` holds of the local (decision 4431). Then `lo < j < xs.len` proves `get`'s `i < s.len`, and `o = lo + 1 <= j < xs.len <= out.len` proves `out[o]`. The returned `xs.len - w` is at most `xs.len - 1` and at least `0` (its type's range), so adding 1 stays at most `xs.len`. Window 2 over [1, 2, 3, 4]: out = [3, 5, 7], returns 3; 3 + 5 + 7 + 3 is 18.
//~ OUTCOME value 18
use std::slice::{get as slice_get, replace_at as slice_replace};
fn window(xs: &Slice[_] Int, w: usize, out: &mut Slice[_] Int) -> usize
    requires w > 0, w <= xs.len, xs.len <= out.len
{
    let s = 0;
    for i in 0usize..w {
        s = s +% slice_get<Int>(xs, i);
    };
    let first = slice_replace<Int>(&mut *out, 0usize, s);
    for j in w..xs.len {
        let lo = sub_proved(j, w);
        s = s +% slice_get<Int>(xs, j) -% slice_get<Int>(xs, lo);
        let o = add_proved(lo, 1usize);
        let old = slice_replace<Int>(&mut *out, o, s);
    };
    add_proved(sub_proved(xs.len, w), 1usize)
}
fn main() -> Int {
    let xs = [1, 2, 3, 4];
    let out = array_repeat(0, 4usize);
    let n = window(array_view(&xs), 2usize, array_view_mut(&mut out));
    array_get(&out, 0usize) +% array_get(&out, 1usize) +% array_get(&out, 2usize) +% wrap<usize, Int>(n)
}
//| fn window(xs: &[Int], w: usize, out: &mut [Int]) -> usize
//|     requires w > 0, w <= xs.len(), xs.len() <= out.len()
//| {
//|     let s = 0;
//|     for i in 0usize..w { s = s +% xs[i] }
//|     out[0] = s;
//|     for j in w..xs.len() {
//|         let lo = j - w;
//|         s = s +% xs[j] -% xs[lo];
//|         out[lo + 1] = s;
//|     }
//|     xs.len() - w + 1
//| }
