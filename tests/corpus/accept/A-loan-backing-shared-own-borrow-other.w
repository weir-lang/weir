// corpus.md §5.K.155 A-loan-backing-shared-own-borrow-other ✅ R-loan-backing-shared-own-borrow's neighbour: the clause's borrow of `self.n` is shared, directly or handed to a function with the arena, or its writer of `self` ended before the release
// Decision 3250. A shared borrow meets the backing's `k.pk()`, which only reads, in a mode it shares, and one used first is not held there (value 6). Since R-SharedState clause 8 (decisions 8061, 8062) a `mut` field is a cell no `shared` clause borrows: `KR` and `KF` lend an `n` declared without `mut`, which no clause writes, and `KE`, which took `&mut self.n` and read it before the release, now calls a closure writing `self.n` there, the writer `unseen_meet` still meets beside an op argument's owner.
//~ OUTCOME value 6
effect Use<T> { tail op u(x: T) -> Int; tail op pk() -> Int; }
handler Tr2[up: Alloc, k: Use<Arena>] for Alloc region up {
    tail alloc(l: Layout) { let r = k.pk(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = k.pk(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
handler KR(n: Int) for Use<Arena> shared {
    tail u(x: Arena) { let q = &self.n; destroy x; *q }
    tail pk() { self.n }
}
handler KE(mut n: Int) for Use<Arena> shared {
    tail u(x: Arena) { let w = || -> Unit { self.n = self.n +% 0 }; w(); destroy x; self.n }
    tail pk() { self.n }
}
fn get(q: &Int, x: Arena) -> Int { destroy x; *q }
handler KF(n: Int) for Use<Arena> shared {
    tail u(x: Arena) { get(&self.n, x) }
    tail pk() { self.n }
}
fn main[al: Alloc]() -> Int {
    let r = with k = KR(1) { with t = Tr2[al, k] { let a = arena[t](); with a { let b = rc[a.alloc](5); destroy b }; k.u(a) } };
    let e = with k = KE(2) { with t = Tr2[al, k] { let a = arena[t](); with a { let b = rc[a.alloc](5); destroy b }; k.u(a) } };
    let f = with k = KF(3) { with t = Tr2[al, k] { let a = arena[t](); with a { let b = rc[a.alloc](5); destroy b }; k.u(a) } };
    r +% e +% f
}
