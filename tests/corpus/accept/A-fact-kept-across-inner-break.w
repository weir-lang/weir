// corpus.md §5.W.1 A-fact-kept-across-inner-break ✅ R-OverflowFact clause 6: a `break` out of an inner loop carries the facts that held at it, so `16 <= s.len` and `step < 4` from outside the inner loop still prove the outer loop's `sub_proved` and `add_proved` (decision 3869)
// Before decision 3869 a jump kept no fact, so the inner loop's exit, and through it the outer loop's back edge and head, knew nothing. Value `4 · (20 − 16)` = 16.
//~ OUTCOME value 16
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_mut as buf_slice_mut};
fn count(s: &Slice[_] u8) -> usize {
    let total = 0usize;
    if 16usize <= s.len {
        let step = 0usize;
        loop {
            if step < 4usize {
                total = total +% sub_proved(s.len, 16usize);
                let c = 0usize;
                loop { if c < 4usize { if c == step { break } else { c = add_proved(c, 1usize) } } else { break } };
                step = add_proved(step, 1usize);
            } else { break }
        }
    } else { () };
    total
}
fn main[a: Alloc, f: Free]() -> Int {
    let b = buf_with_capacity<u8>[a](20usize);
    let k = 0;
    loop { if k < 20 { buf_push<u8>[a](&mut b, 1u8); k = k +% 1 } else { break } };
    let r = if 20usize <= b.len {
        let w = buf_slice_mut<u8>(&mut b, 0usize, 20usize);
        count(&*w)
    } else { 0usize };
    destroy[f] b;
    sat<usize, Int>(r)
}
