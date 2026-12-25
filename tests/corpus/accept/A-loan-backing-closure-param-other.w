// corpus.md §5.K.155 A-loan-backing-closure-param-other ✅ R-Loan clause 12: R-loan-backing-closure-param's neighbours: arenas over an allocator that performs on another instance, and one over an allocator that performs on the same, under a `shared` receiver whose borrow is only read (decision 16513)
//~ OUTCOME value 18
effect P { tail op p(f: fn() -> Int) -> Int; tail op pk() -> &Int; tail op q() -> Int; }
handler HP(m: Int, mut n: Int) for P { tail p(f: fn() -> Int) { let r = &mut self.n; let v = f(); *r = *r +% 1; v +% *r } tail pk() { &self.m } tail q() { self.n = self.n +% 10; self.n } }
handler Tr[up: Alloc, k: P] for Alloc region up {
    tail alloc(l: Layout) { let r = k.q(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = k.q(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct V: forget copy { x: Int }
fn put(r: &Arena) -> Int { let v = alloc_ref(r, V { x: 1 }); v.x }
fn under[c: P](r: &Arena) -> Int { c.p(|| -> Int { put(r) }) }
fn beside[c: P](r: &Arena) -> Int { let b = c.pk(); put(r) +% *b }
fn makes[t: Alloc](j: fn(&Arena) -> Int) -> Int { let r = arena[t](); let n = j(&r); destroy r; n }
fn brings(r: Arena, j: fn(&Arena) -> Int) -> Int { let n = j(&r); destroy r; n }
effect O { tail op o(j: fn(&Arena) -> Int) -> Int; }
handler HO[t: Alloc] for O { tail o(j: fn(&Arena) -> Int) { makes[t](j) } }
fn mid[c: P, t: Alloc]() -> Int { makes[t](|r: &Arena| -> Int { under[c](r) }) }
fn mid_brings[c: P](x: Arena) -> Int { brings(x, |r: &Arena| -> Int { beside[c](r) }) }
effect Rd { tail op rd() -> &Int; tail op see() -> Int; }
handler HRd(m: Int) for Rd shared { tail rd() { &self.m } tail see() { self.m } }
handler Tz[up: Alloc, k: Rd] for Alloc region up {
    tail alloc(l: Layout) { let r = k.see(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = k.see(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn main[al: Alloc]() -> Int { with a = HP(0, 0) { with b = HP(0, 0) { with t = Tr[al, b] {
    let v1 = makes[t](|r: &Arena| -> Int { under[a](r) });
    let v2 = makes[t](|r: &Arena| -> Int { let m = a.pk(); put(r) +% *m });
    let v3 = brings(arena[t](), |r: &Arena| -> Int { beside[a](r) });
    let v4 = with o = HO[t] { o.o(|r: &Arena| -> Int { under[a](r) }) };
    let v5 = with d = HRd(5) { with z = Tz[al, d] { makes[z](|r: &Arena| -> Int { let m = d.rd(); put(r) +% *m }) } };
    v1 +% v2 +% v3 +% v4 +% v5 +% mid[a, t]() +% mid_brings[a](arena[t]())
} } } }
