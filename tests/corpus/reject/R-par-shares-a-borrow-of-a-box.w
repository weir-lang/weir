// corpus.md §5.K.207 R-par-shares-a-borrow-of-a-box ❌ R-Par: the branches read by an `&mut` into a box around them
// A borrow shares what it is of, which is not portable.
//~ ERROR R-Par @16
//~ UNCHECKED violation migration
effect E {
    tail op get() -> Int;
}
struct B: forget affine copy { v: Int }
handler C[th: Threads, al: Alloc] for E shared cross {
    tail get() { 0 } finally {
        let a = arena[al]();
        with a {
            let b = new[a.alloc] B { v: 7 };
            let c = atomic(0);
            let z_w = &mut b.v;
            par[th] i in 0..2 { atomic_store(&c, *z_w, SeqCst) };
            destroy[] b
        };
        destroy a
    }
}
fn main[th: Threads, al: Alloc]() -> Int { with c = C[th, al] { c.get() } }

