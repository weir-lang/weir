// corpus.md §5.K.12 R-op-arg-abort ❌ W-ExplicitDrop

// A closure performing `c.y(1)` is called with tracked owner `a` live: `Can`'s `cancel` unwinds through the call, where `a` is live and unguarded (explicit-drop monitor). Vehicle (round r13000): the closure was an inline `Nursery.spawn_local` child, whose abort crossed the perform site the same way.
//~ ERROR W-ExplicitDrop @11
//~ UNCHECKED violation explicit-drop
effect Y { once op y(v: Int) -> Int; }
handler Can for Y { once y(v: Int) cont k { event("caught"); cancel k; 0 } }
fn main[al: Alloc]() -> Int {
    with c = Can {
        let a = tracked_arena[al]();
        let g = || -> Unit { let v = c.y(1); () };
        g();
        destroy a;
        1
    }
}
