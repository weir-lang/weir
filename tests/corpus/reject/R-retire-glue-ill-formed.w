// corpus.md §5.L.10 R-retire-glue-ill-formed ❌ W-Name
// Drop glue reached only through a `Buf`'s, which destroys its elements, is checked: its body names nothing in scope.
//~ ERROR W-Name @6
//~ UNCHECKED ill-formed
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
struct G: destruct { v: Int } drop { event(nope) }
fn main[al: Alloc]() -> Unit {
    let v = buf_with_capacity<G>[al](1usize);
    buf_push<G>[al](&mut v, G { v: 1 });
    destroy v
}
//| use std::buf::{Buf};
//| struct G: destruct { v: Int } drop { event(nope) }
//| fn main() with Alloc {
//|     let v: Buf<G> = Buf::with_capacity(1);
//|     v.push(G { v: 1 });
//| }
