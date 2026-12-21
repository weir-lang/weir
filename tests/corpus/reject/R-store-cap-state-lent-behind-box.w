// corpus.md §5.K R-store-cap-state-lent-behind-box ❌ R-Escape: R-store-cap-state-lent-behind-ref with `S`'s field a `Box` of the borrow of `w` and `peek` handing out `&Box[_] &Int`.
// What a supplied lending capability's fields borrow is handed to every lent position, typed there, through boxes too (R-Store clause 15; decision 15465).
//~ ERROR R-Escape @16
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect Rd { tail op peek() -> &Box[_] &Int; }
handler S[fr: Free](p: Box[_] &Int) for Rd { tail peek() { &self.p } finally { let b = self.p; destroy b } }
effect E { tail op get() -> &mut &Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } finally { let b = self.k; destroy b } }
fn put[e: E](p: &Int) -> Unit { let q = e.get(); *q = p; () }
fn f[rd: Rd, e: E]() -> Int { let pp = rd.peek(); put[e](**pp); 0 }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) { let w = 2; with s = S[fr](new[al] (&w)) { f[s, h]() }; 0 };
    *r
}
