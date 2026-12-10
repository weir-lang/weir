// corpus.md §5.K.115 A-pool-alloc-box-buf-backing ✅ R-Owner: an activated pool's `alloc` boxes a value with glue, is handed to a function that boxes, backs a `Buf`'s storage and an arena's chunks, beside a `gen_new` node of the same pool
// Natively each block through `p.alloc` is a node of the pool that no handle names, given back at `destroy p` with the `gen_new` node, and the arena over `p.alloc` takes its chunks so (`weir_rt_pool_backing`; decision 884). Value 16, trace `s`.
//~ OUTCOME value 16
//~ TRACE s
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
struct S: destruct { n: Int } drop { event("s") }
struct P: forget { x: Int }
fn mk[a: Alloc](n: Int) -> Int {
    let b = new[a] P { x: n };
    let v = b.x;
    destroy b;
    v
}
fn main[al: Alloc]() -> Int {
    let p = pool[al]();
    let v = with p {
        let b = new[p.alloc] S { n: 4 };
        let n = b.n;
        destroy b;
        let k = mk[p.alloc](5);
        let w = buf_with_capacity<Int>[p.alloc](4usize);
        buf_push<Int>[p.alloc](&mut w, 6);
        destroy[p.free] w;
        let a = arena[p.alloc]();
        let c = alloc_ref(a, P { x: 7 });
        let z = c.x;
        n +% k +% z
    };
    let g = gen_new(p, P { x: 1 });
    destroy p;
    v
}
