// corpus.md §5.D A-unbox-arena ✅ A box in an arena or a pool: unboxing frees nothing the owner keeps, or gives the pool's node back through the owner's `free` (value 12)

// An arena owns its boxes' storage (R-Owner), so `unbox(b)` of a `Box[s] P` copies the payload out and releases nothing until `destroy s`. A pool's box is freed through `o.free`, as `destroy[o.free]` frees it.
//~ OUTCOME value 12
struct P: destruct { x: Int }
fn main[al: Alloc]() -> Int {
    let s = arena[al]();
    let b = with s { new[s.alloc] P { x: 5 } };
    let p = with s { unbox(b) };
    destroy s;
    let o = pool[al]();
    let c = with o { new[o.alloc] P { x: 7 } };
    let q = with o { unbox[o.free](c) };
    destroy o;
    let v = p.x +% q.x;
    destroy p;
    destroy q;
    v
}
