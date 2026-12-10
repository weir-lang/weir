// corpus.md §5.K.13 A-migrate-clause-returns-below-with-excl ✅ R-Migrate: A-migrate-clause-returns-below-with with an exclusive `Cnt` used after the `with` of the clause the moved body performed: its token stays on its thread (decision 13680; review probe a4.w)

effect E { once op e() -> Unit; }
handler H for E { once e() cont k { resume k(()) } }
effect C { tail op get() -> Int; }
handler Cnt(mut n: Int) for C { tail get() { self.n = self.n +% 1; self.n } }
fn hop[h: E]() -> Unit {
    with io = WorkStealing { io.readable(); h.e() }
}
fn main() -> Int {
    with c = Cnt(0) {
        with h = H { hop[h]() };
        c.get()
    }
}
