// corpus.md §5.L.5 A-noreentry-installed-handler-apart ✅ R-NoReentry: R-noreentry-installed-handler's neighbour whose `main` supplies two instances (decision 16510)
//~ OUTCOME value 45
effect P { tail op p(f: fn() -> Int) -> Int; tail op q() -> Int; }
handler HP(mut n: Int) for P { tail p(f: fn() -> Int) { let r = &mut self.n; let v = f(); *r = *r +% 1; v +% *r } tail q() { self.n = self.n +% 10; self.n } }
effect G { tail op g() -> Int; }
handler Fw[o: P] for G { tail g() { o.q() } }
fn k[c: P, g: G]() -> Int { c.p(|| -> Int { g.g() }) }
effect W { tail op w() -> Int; }
handler InClause[c: P, d: P] for W { tail w() { with x = Fw[d] { k[c, x]() } } }
handler InFinally[c: P, d: P] for W { tail w() { 1 } finally { let v = with x = Fw[d] { k[c, x]() }; } }
handler Hand[c: P, g: G] for W { tail w() { c.p(|| -> Int { g.g() }) } }
fn inner[c: P, d: P]() -> Int { with x = Fw[d] { with h = Hand[c, x] { h.w() } } }
fn main() -> Int { with a = HP(0) { with b = HP(0) {
    let v1 = with w = InClause[a, b] { w.w() };
    let v2 = with w = InFinally[a, b] { w.w() };
    v1 +% v2 +% inner[a, b]()
} } }
