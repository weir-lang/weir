// corpus.md §5.K A-escape-cursor-handed-beside-an-exclusive-borrow ✅ `run` writes through `it` where it points, in the local, and nothing past there: `out`, which it is handed too, is stored in no value of `pool`
//~ OUTCOME value 1
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::iter as buf_iter, BufIter};
fn run[al: Alloc](it: &mut BufIter<Int>, out: &mut Buf<Int>) -> Unit { buf_push<Int>[al](&mut *out, 1) }
fn main[al: Alloc]() -> usize {
    let pool = arena[al]();
    with pool {
        let made: Buf<Int>[pool] = buf_new<Int>[pool.alloc]();
        let out: Buf<Int>[pool] = buf_new<Int>[pool.alloc]();
        let it: BufIter<Int>[pool] = buf_iter<Int>(&made);
        run[pool.alloc](&mut it, &mut out);
        let n = out.len;
        destroy out;
        destroy made;
        n
    }
}
