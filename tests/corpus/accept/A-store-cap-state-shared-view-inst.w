// corpus.md §5.K A-store-cap-state-shared-view-inst ✅ value 6: A-store-cap-state-shared-view with the shared view taken of what a Δ_inst capability `I` lends `&mut` (main's `o`); `f` is handed `&x` and `o2`.
// A handler's op handing out a shared view of its Δ_inst's lent storage has no holder position, so `f[o2](&x)` lands nothing in `o` (R-Store clauses 14, 15; W-Type clause 15; decision 15466).
// --- shared setup ---
effect In { tail op look() -> &mut Option<&Int>; }
fn reb(p: &mut Option<&Int>) -> &mut Option<&Int> { p }
handler I[fr: Free](k: Box[_] &mut Option<&Int>) for In { tail look() { reb(*self.k) } finally { let b = self.k; destroy b } }
effect Rd { tail op peek() -> &Option<&Int>; }
fn sh(p: &mut Option<&Int>) -> &Option<&Int> { &*p }
handler O[i: In] for Rd { tail peek() { sh(i.look()) } }
fn f[rd: Rd](v: &Int) -> Int { let o = rd.peek(); match *o { Some(p) => *p, None => *v } }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 3;
    let o: Option<&Int> = Some<&Int>(&z);
    let a = with i = I[fr](new[al] (&mut o)) { with o2 = O[i] { let x = 1; f[o2](&x) } };
    match o { Some(p) => *p +% a, None => a }
}
