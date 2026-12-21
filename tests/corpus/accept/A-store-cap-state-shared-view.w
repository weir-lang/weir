// corpus.md §5.K A-store-cap-state-shared-view ✅ value 6: `peek` hands out `&Option<&Int>`, a shared view of main's `o`, which `s`'s field borrows `&mut`; `f` is handed `&x` and `s`, and `x` ends before `o` is read.
// No store goes through a shared view, so what `peek` hands out is no holder position and `f[s](&x)` lands nothing in `o` (R-Store clauses 14, 15; W-Type clause 15; decision 15466).
// --- shared setup ---
effect Rd { tail op peek() -> &Option<&Int>; }
fn sh(p: &mut Option<&Int>) -> &Option<&Int> { &*p }
handler S[fr: Free](k: Box[_] &mut Option<&Int>) for Rd { tail peek() { sh(*self.k) } finally { let b = self.k; destroy b } }
fn f[rd: Rd](v: &Int) -> Int { let o = rd.peek(); match *o { Some(p) => *p, None => *v } }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 3;
    let o: Option<&Int> = Some<&Int>(&z);
    let a = with s = S[fr](new[al] (&mut o)) { let x = 1; f[s](&x) };
    match o { Some(p) => *p +% a, None => a }
}
