// corpus.md §5.L.10 R-retire-glue-linear ❌ R-Linear
// Drop glue reached only through a `Buf`'s, which destroys its elements, is checked like any destroy's: `G`'s leaks a linear value.
//~ ERROR R-Linear @7
//~ UNCHECKED violation linear
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
struct H: linear { n: Int }
struct G: destruct { v: Int } drop { let h = H { n: 1 }; event("gdrop") }
fn main[al: Alloc]() -> Unit {
    let v = buf_with_capacity<G>[al](1usize);
    buf_push<G>[al](&mut v, G { v: 1 });
    destroy v
}
//| use std::buf::{Buf};
//| fn main() with Alloc {
//|     let v: Buf<G> = Buf::with_capacity(1);
//|     v.push(G { v: 1 });
//| }
