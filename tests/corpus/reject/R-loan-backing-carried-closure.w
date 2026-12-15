// corpus.md §5.K.155 R-loan-backing-carried-closure ❌ R-HandOut, R-Bound, R-Loan: a closure that uses an arena its code was handed (over `Tr`, whose clauses enter `p`, or `Tr2[al, k]`, whose clauses perform on `k`) runs where code holding a loan runs it: a callee holding a borrow of `p` across its callback, the code's own borrow across a call or a perform handing it, a closure handing it on, drop glue, a clause and a `finally` with their arena field, a clause of `k` calling it under its receiver, and a function also handed an arena it destroys first
// Decision 3351 (hole, found by review during the R-Loan × R-Owner × R-Unseen simplification attempt, decision 3350). The backing of an owner the code was handed had no instance a closure's effect could carry, so only the point naming the owner met it: the loans live where the closure runs were met by nobody. Now that backing is a stand-in instance among the backings the closure carries (`Eff::backs`), met where it runs: recorded `loan of p across the backing of x` for the caller (R-Loan at each call), or judged in place in handler code (R-Bound, `p: shared`, `k: shared`). Receiver-loan monitor.
//~ ERROR R-HandOut @16
//~ ERROR R-Loan @45
//~ ERROR R-Loan @46
//~ ERROR R-Loan @47
//~ ERROR R-Loan @48
//~ ERROR R-Bound @49
//~ ERROR R-Bound @50
//~ ERROR R-Loan @51
//~ ERROR R-Loan @52
//~ ERROR R-Loan @55
//~ ERROR R-Bound @56
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct V: forget copy { x: Int }
fn h[p: Peek](g: fn() -> Int) -> Int { let q = p.peek(); let n = g(); n +% *q }
fn id(g: fn() -> Int) -> Int { g() }
fn callee[p: Peek](x: Arena) -> Int { let n = h[p](|| -> Int { let r = alloc_ref(x, V { x: 1 }); r.x }); destroy x; n }
fn own[p: Peek](x: Arena) -> Int { let n = with x { let q = p.peek(); let m = id(|| -> Int { let b = rc[x.alloc](5); let v = *b; destroy b; v }); m +% *q }; destroy x; n }
fn nested[p: Peek](x: Arena) -> Int { let n = h[p](|| -> Int { id(|| -> Int { let r = alloc_ref(x, V { x: 1 }); r.x }) }); destroy x; n }
struct WG: destruct { a: Arena } drop[p: Peek] { let a = self.a; let n = h[p](|| -> Int { let r = alloc_ref(a, V { x: 1 }); r.x }); destroy a }
effect Go { tail op go() -> Int; }
handler HC[p: Peek](a: Arena) for Go { tail go() { h[p](|| -> Int { let r = alloc_ref(self.a, V { x: 1 }); r.x }) } finally { let a = self.a; destroy a } }
handler HF[p: Peek](a: Arena) for Go { tail go() { 1 } finally { let n = h[p](|| -> Int { let r = alloc_ref(self.a, V { x: 1 }); r.x }); let a = self.a; destroy a } }
effect Use { tail op u(g: fn() -> Int) -> Int; tail op pk() -> Int; }
handler K(mut n: Int) for Use { tail u(g: fn() -> Int) { g() } tail pk() { self.n } }
handler Tr2[up: Alloc, k: Use] for Alloc region up {
    tail alloc(l: Layout) { let r = k.pk(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = k.pk(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn perform[k: Use](x: Arena) -> Int { let n = k.u(|| -> Int { let r = alloc_ref(x, V { x: 1 }); r.x }); destroy x; n }
fn performed[p: Peek, k: Use](x: Arena) -> Int { let n = with x { let q = p.peek(); let m = k.u(|| -> Int { let b = rc[x.alloc](5); let v = *b; destroy b; v }); m +% *q }; destroy x; n }
handler HE[k: Use](a: Arena) for Go { tail go() { k.u(|| -> Int { let r = alloc_ref(self.a, V { x: 1 }); r.x }) } finally { let a = self.a; destroy a } }
fn two[p: Peek](x1: Arena, x2: Arena) -> Int { destroy x1; let n = h[p](|| -> Int { let r = alloc_ref(x2, V { x: 1 }); r.x }); destroy x2; n }
fn main[al: Alloc]() -> Int {
    let n = with p = P(1) { with t = Tr[al, p] {
        let n1 = callee[p](arena[t]());
        let n2 = own[p](arena[t]());
        let n3 = nested[p](arena[t]());
        let w = WG { a: arena[t]() }; destroy[p] w;
        let n4 = with c = HC[p](arena[t]()) { c.go() };
        let n5 = with c = HF[p](arena[t]()) { c.go() };
        let n6 = with k = K(1) { performed[p, k](arena[t]()) };
        let n7 = two[p](arena[al](), arena[t]());
        n1 +% n2 +% n3 +% n4 +% n5 +% n6 +% n7
    } };
    let m = with k = K(1) { with t2 = Tr2[al, k] { perform[k](arena[t2]()) } };
    let e = with k = K(1) { with t2 = Tr2[al, k] { with h = HE[k](arena[t2]()) { h.go() } } };
    n +% m +% e
}
