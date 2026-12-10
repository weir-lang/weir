// corpus.md §5.K.80 R-finally-own-free-destroy-shape ❌ R-Escape: a `shared` handler's `finally` holds a payload borrow of `self.e` across `destroy[c] b`, whose reclaim runs the own `free` clause, which replaces `self.e`
// Found by mutation (decision 9740, stream MutCheck's record 9695); present at 03f05e3e7. The reclaim of a box is entered beside its glue (`glue_point`'s `beside`), and only the point's own code reached the own instance's clauses' write (decision 768): entering the own capability in `finally` now happens wherever the entry is checked (`entry_check`), so the frees' entry retires the variant nodes of `self` as a perform on `c` does. Shape monitor.
//~ ERROR R-Escape @11
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
struct K: forget copy { n: Int }
handler H[up: Alloc](mut e: Opt) for Free region up shared {
    tail free(p: Mem[_]) { self.e = Empty; up.free(p) }
    finally[c] {
        match &self.e {
            Full(p) => { let b = new[up] K { n: 5 }; destroy[c] b; let v = *p; () },
            Empty => ()
        }
    }
}
fn main[al: Alloc]() -> Unit { with h = H[al](Full(4)) { () } }
