// corpus.md §5.E R-retire-row-generic-borrow ❌ R-Escape
// A generic `unlink` pushes its node into the buffer behind its `&mut` parameter; the key is a `G` borrowing `a`, bound in a block that ends before `destroy v` runs the node's glue: the call hands `v` what `n` borrows, `a`, which ends first (R-Store clause 4, R-Escape at the call).
//~ UNCHECKED violation borrow-liveness

// --- shared setup ---
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
struct G: destruct { r: &Int } drop { let x = *self.r; event("g") }
struct Node<K, V>: destruct { key: K, val: V } drop { event("node destroyed") }
// --- case ---
//~ ERROR R-Escape @16
fn unlink<K, V>[al: Alloc](v: &mut Buf<Node<K, V>>, n: Node<K, V>) -> Unit { buf_push<Node<K, V>>[al](v, n) }
fn main[al: Alloc, fr: Free]() -> Unit {
    let v = buf_with_capacity<Node<G, Int>>[al](1usize);
    {
        let a = 5;
        unlink<G, Int>[al](&mut v, Node<G, Int> { key: G { r: &a }, val: 3 })
    };
    destroy[fr] v
}
