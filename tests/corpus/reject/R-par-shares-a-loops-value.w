// corpus.md §5.K.207 R-par-shares-a-loops-value ❌ R-Par: an `Rc` that is a `loop`'s value is shared by the branches
// A local of any type but code is judged by its type, whatever it is made by.
//~ ERROR R-Par @8
//~ UNCHECKED violation migration
effect E { tail op get() -> Int; }
handler C[th: Threads, al: Alloc, fr: Free] for E shared cross {
    tail get() { 0 }
    finally { let r = loop { break rc[al](1) }; par[th] i in 0..2 { let v = *r; () }; destroy r }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int { with c = C[th, al, fr] { c.get() } }

