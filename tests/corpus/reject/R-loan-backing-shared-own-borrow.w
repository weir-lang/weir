// corpus.md §5.K.155 R-loan-backing-shared-own-borrow ❌ R-Loan, R-SharedState: a `shared` handler's clause holds `&mut self.n` where the backing of its arena argument runs, which performs on the same instance: destroying it, allocating through it, handing it with the borrow to a function, from a closure, at `T = Arena`, and handing it on to a Δ_inst op
// Decision 3250 (hole, found by mutation: `WEIR_MUT_SEED=20261104`, mutant 2191161 of A-loan-backing-self-perform-other, `mut-flip > borrow-flip`). The check of handler code's unseen backings met the borrows of each capability in its scope, but a clause's own instance is bound in none, and under a `shared` receiver the perform's hold is shared, so an exclusive borrow of `self`'s state was met by neither. Receiver-loan monitor.
//~ ERROR R-Loan @23
//~ ERROR R-SharedState @23
//~ ERROR R-Loan @27
//~ ERROR R-SharedState @27
//~ ERROR R-Loan @32
//~ ERROR R-SharedState @32
//~ ERROR R-Loan @36
//~ ERROR R-SharedState @36
//~ ERROR R-Loan @40
//~ ERROR R-SharedState @40
//~ ERROR R-Loan @46
//~ ERROR R-SharedState @46
//~ UNCHECKED violation receiver-loan
effect Use<T> { tail op u(x: T) -> Int; tail op pk() -> Int; }
handler Tr2[up: Alloc, k: Use<Arena>] for Alloc region up {
    tail alloc(l: Layout) { let r = k.pk(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = k.pk(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
handler KD(mut n: Int) for Use<Arena> shared {
    tail u(x: Arena) { let q = &mut self.n; destroy x; *q }
    tail pk() { self.n }
}
handler KA(mut n: Int) for Use<Arena> shared {
    tail u(x: Arena) { let q = &mut self.n; with x { let b = rc[x.alloc](5); destroy b }; destroy x; *q }
    tail pk() { self.n }
}
fn set(q: &mut Int, x: Arena) -> Int { destroy x; *q }
handler KF(mut n: Int) for Use<Arena> shared {
    tail u(x: Arena) { set(&mut self.n, x) }
    tail pk() { self.n }
}
handler KC(mut n: Int) for Use<Arena> shared {
    tail u(x: Arena) { let f = |y: Arena| -> Int { let q = &mut self.n; destroy y; *q }; f(x) }
    tail pk() { self.n }
}
handler KT<T: destruct>(mut n: Int) for Use<T> shared {
    tail u(x: T) { let q = &mut self.n; destroy x; *q }
    tail pk() { self.n }
}
effect Eat { tail op eat(x: Arena) -> Unit; }
handler E for Eat shared { tail eat(x: Arena) { destroy x } }
handler KE[e: Eat](mut n: Int) for Use<Arena> shared {
    tail u(x: Arena) { let q = &mut self.n; e.eat(x); *q }
    tail pk() { self.n }
}
fn main[al: Alloc]() -> Int {
    let d = with k = KD(1) { with t = Tr2[al, k] { let a = arena[t](); with a { let b = rc[a.alloc](5); destroy b }; k.u(a) } };
    let c = with k = KA(1) { with t = Tr2[al, k] { k.u(arena[t]()) } };
    let f = with k = KF(1) { with t = Tr2[al, k] { let a = arena[t](); with a { let b = rc[a.alloc](5); destroy b }; k.u(a) } };
    let l = with k = KC(1) { with t = Tr2[al, k] { let a = arena[t](); with a { let b = rc[a.alloc](5); destroy b }; k.u(a) } };
    let g = with k = KT<Arena>(1) { with t = Tr2[al, k] { let a = arena[t](); with a { let b = rc[a.alloc](5); destroy b }; k.u(a) } };
    let h = with e = E { with k = KE[e](1) { with t = Tr2[al, k] { let a = arena[t](); with a { let b = rc[a.alloc](5); destroy b }; k.u(a) } } };
    d +% c +% f +% l +% g +% h
}
