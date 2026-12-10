// corpus.md §5.K.13 A-migrate-nonstrict-resume-stays-excl ✅ R-Migrate: as A-migrate-nonstrict-resume-stays with an exclusive stateful handler used after the call (decision 13650; review probe h3.w)

effect E { once op e() -> Unit; }
handler H for E { once e() cont k { resume k(()) } }
effect C { tail op get() -> Int; }
handler Cnt(mut n: Int) for C { tail get() { self.n = self.n +% 1; self.n } }
fn hop[h: E]() -> Unit {
    with io = WorkStealing { io.readable(); h.e() }
}
fn main() -> Int {
    with c = Cnt(0) {
        with h = H {
            hop[h]();
            c.get()
        }
    }
}
