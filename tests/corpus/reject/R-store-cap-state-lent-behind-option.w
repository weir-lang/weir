// corpus.md §5.K R-store-cap-state-lent-behind-option ❌ R-Escape: R-store-cap-state-lent-behind-ref with `peek` handing out `&Option<&Int>`, a borrow of a field holding an `Option` of a borrow of `w`.
// What a supplied lending capability's fields borrow is handed to every lent position, typed there, whether or not its state fits the position (R-Store clause 15; decision 15465).
//~ ERROR R-Escape @16
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect Rd { tail op peek() -> &Option<&Int>; }
handler S(o: Option<&Int>) for Rd { tail peek() { &self.o } }
effect E { tail op get() -> &mut &Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } finally { let b = self.k; destroy b } }
fn put[e: E](p: &Int) -> Unit { let q = e.get(); *q = p; () }
fn f[rd: Rd, e: E]() -> Int { let o = rd.peek(); match *o { Some(p) => { put[e](p); 0 }, None => 0 } }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) { let w = 2; with s = S(Some<&Int>(&w)) { f[s, h]() }; 0 };
    *r
}
