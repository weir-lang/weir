// corpus.md §5.G A-glue-buf-no-diverge ✅ R-NoAmbient clause 2: destroying a `Buf<Buf<Int>>` performs no `diverge`, so a function within an alias without it may (decision 871; formerly R-Residual, research/stdlib.md G11)
// `Buf`'s glue destroys its elements by a counted `for` and names no struct of its own declaration but through its fields, which name none: drop glue runs for `self`, so its own struct's glue is its successor only when a field or its body names that struct (`ConstGraph::names_within`). The elements' glue is the instantiating code's (`destroys`, `glue_of`), here `Buf<Int>`'s, which runs none. Value 7.
//~ OUTCOME value 7
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
limit nodiv = names only {Free} ground {};
fn drop_buf<r: region>[f: Free[r]](v: Buf<Buf<Int>[r]>[r]) -> Unit within nodiv { destroy[f] v }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a {
        let v = buf_with_capacity<Buf<Int>[a]>[a.alloc](1usize);
        buf_push<Buf<Int>[a]>[a.alloc](&mut v, buf_with_capacity<Int>[a.alloc](2usize));
        drop_buf[a.free](v);
    };
    7
}
