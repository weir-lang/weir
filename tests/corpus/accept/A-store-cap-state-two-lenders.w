// corpus.md §5.K A-store-cap-state-two-lenders ✅ value 5: two capabilities whose ops each lend an `&mut Option<&Int>` are supplied to one call, which stores the borrow it is given through each; `x` outlives both handlers and every read
// Neither lent position's type can hold a borrow of what the other capability lends (`may_borrow_into`), so neither instance lands in the other's storage (R-Store clause 15; decision 15462).
// --- shared setup ---
effect E { tail op get() -> &mut Option<&Int>; }
effect F { tail op put_here() -> &mut Option<&Int>; }
fn reb<T>(p: &mut T) -> &mut T { p }
handler H[fr: Free](k: Box[_] &mut Option<&Int>) for E { tail get() { reb<Option<&Int>>(*self.k) } finally { let b = self.k; destroy b } }
handler G[fr: Free](k: Box[_] &mut Option<&Int>) for F { tail put_here() { reb<Option<&Int>>(*self.k) } finally { let b = self.k; destroy b } }
fn put[e: E, f: F](v: &Int) -> Unit { let c = e.get(); *c = Some<&Int>(v); let d = f.put_here(); *d = Some<&Int>(v); () }
fn main[al: Alloc, fr: Free]() -> Int {
    let x = 5;
    let s: Option<&Int> = None<&Int>();
    let s2: Option<&Int> = None<&Int>();
    with h = H[fr](new[al] (&mut s)) { with g = G[fr](new[al] (&mut s2)) { put[h, g](&x); 0 }; 0 };
    let y = 9;
    match s { Some(r) => *r, None => 0 }
}
