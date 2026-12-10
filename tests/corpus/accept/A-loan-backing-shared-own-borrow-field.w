// corpus.md §5.K.155 A-loan-backing-shared-own-borrow-field ✅ R-loan-backing-shared-own-borrow's neighbour: the `shared` clause holding a closure that writes `self.n` allocates through its arena field, hands a borrow of its arena field to a closure that allocates through it, or releases the `with`'s value `r`, an arena over the root's `Alloc`
// Decision 3250. Only an owner an op argument brings may be backed by the clause's own instance: a field's was its constructor's argument and the `with`'s value outlives every backing naming the instance, so none meets the writer (value 3). The clauses held `&mut self.n`, a borrow of a `mut` field, a cell no `shared` clause borrows since R-SharedState clause 8 (decisions 8061, 8062); a closure writing `self` is the writer `unseen_meet` still meets beside an op argument's owner.
//~ OUTCOME value 3
struct V: forget copy { x: Int }
effect Mk { tail op mk() -> Int; }
handler AH(mut n: Int, a: Arena) for Mk shared {
    tail mk() { let w = || -> Unit { self.n = self.n +% 0 }; let r = alloc_ref(self.a, V { x: 5 }); w(); self.n }
    finally { let a = self.a; destroy a }
}
handler BH(mut n: Int, a: Arena) for Mk shared {
    tail mk() { let w = || -> Unit { self.n = self.n +% 0 }; let f = |b: &Arena| -> Int { let r = alloc_ref(b, V { x: 5 }); 0 }; let z = f(&self.a); w(); self.n }
    finally { let a = self.a; destroy a }
}
effect Q { once op a() -> Unit; }
handler D[al: Alloc](mut n: Int) for Q shared {
    once a() cont k { let r = resume k(()); let w = || -> Unit { self.n = 1 }; destroy r; w(); arena[al]() }
}
fn main[al: Alloc]() -> Int {
    let n = with h = AH(2, arena[al]()) { h.mk() };
    let m = with h = BH(0, arena[al]()) { h.mk() };
    let d = with h = D[al](1) { h.a(); let a = arena[al](); with a { let b = rc[a.alloc](5); destroy b }; a };
    destroy d;
    n +% m +% 1
}
