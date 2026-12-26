// corpus.md §5.K.207 R-dyn-boxed-closure-allocates-by-an-owner ❌ R-Dyn: a boxed closure allocates by `a.alloc` of an arena around it
// The region form of a capability captures the owner, and writes it.
//~ ERROR R-Dyn @13
//~ UNCHECKED violation object-liveness
effect E {
    tail op get() -> Int;
}
struct B: forget { v: Int }
handler C[th: Threads cross, al: Alloc] for E shared cross {
    tail get() { 0 } finally { par[th] i in 0..2 {
        let a = arena[al]();
        with a {
            let f = dyn[a.alloc] || -> Int {
                let p = alloc_raw<Int>[a.alloc](1usize);
                i
            };
            destroy[] f
        };
        destroy a
    }
    }
}
fn main[th: Threads, al: Alloc]() -> Int { with c = C[th, al] { c.get() } }

