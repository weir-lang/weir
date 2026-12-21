// corpus.md §5.K R-store-cap-state-lent-behind-ref ❌ R-Escape: `peek` hands out `&&Int`, a borrow of `S`'s field `p`, which borrows main's `w`; `f` copies the inner borrow where `E` lends (`r`), and `w` ends before `*r`.
// What a supplied lending capability's fields borrow lies past any borrow of its state it lends, so it is handed to every lent position the position's type can hold it in (R-Store clause 15; decision 15465).
//~ ERROR R-Escape @16
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect Rd { tail op peek() -> &&Int; }
handler S(p: &Int) for Rd { tail peek() { &self.p } }
effect E { tail op get() -> &mut &Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } finally { let b = self.k; destroy b } }
fn put[e: E](p: &Int) -> Unit { let q = e.get(); *q = p; () }
fn f[rd: Rd, e: E]() -> Int { let pp = rd.peek(); put[e](*pp); 0 }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) { let w = 2; with s = S(&w) { f[s, h]() }; 0 };
    *r
}
