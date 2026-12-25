// corpus.md §5.K.155 R-loan-backing-closure-param ❌ R-Loan clause 12: a closure holds a loan of the `a` it captures (`a.p`'s receiver, a borrow of its state) where the backing of an arena it is handed runs, and the function or op it is handed to, given an allocator that performs on `a` or an arena over it, hands it that arena (decision 16513)
// The backing of a parameter's owner is the holder's to enter, so the literal records its loans there (`ClosureSig::param_backs`), and handing it on judges them against all its holder is given.
//~ ERROR R-Loan @27
//~ ERROR R-Loan @28
//~ ERROR R-Loan @29
//~ ERROR R-Loan @30
//~ ERROR R-Loan @31
//~ UNCHECKED violation receiver-loan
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
fn main[al: Alloc]() -> Int { with a = HP(0, 0) { with t = Tr[al, a] {
    let v1 = makes[t](|r: &Arena| -> Int { under[a](r) });
    let v2 = makes[t](|r: &Arena| -> Int { let m = a.pk(); put(r) +% *m });
    let v3 = brings(arena[t](), |r: &Arena| -> Int { beside[a](r) });
    let v4 = with o = HO[t] { o.o(|r: &Arena| -> Int { under[a](r) }) };
    v1 +% v2 +% v3 +% v4 +% mid[a, t]() +% mid_brings[a](arena[t]())
} } }
