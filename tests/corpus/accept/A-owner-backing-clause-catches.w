// corpus.md §5.P.2 A-owner-backing-clause-catches ✅
// An owner's backing `t` runs its clauses for the built-ins that refill and release the owner, above a `K::Nested` frame (decision 11410): `alloc` calls `pick`, which leaves a `loop` by `return`, and `free` performs on `p`, whose clause catches a `throw` of its own `with` (decision 707). Neither leaves the clause, which R-Owner clause 6 rules out; the interpreter steps the exit and the abort inside it as anywhere. Value 1.
//~ OUTCOME value 1
effect Peek { tail op peek() -> &Int; }
handler P(n: Int, mut b: Int) for Peek {
    tail peek() {
        let a = with c = C { c.throw("x") };
        &self.n
    }
}
handler C for Throw { raise throw(m: Str) { 0 } }
fn pick(n: Int) -> Int { loop { return n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let k = pick(1); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn main[al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let a = arena[t]();
        let v = with a { let x = rc[a.alloc](1); let v = *x; destroy x; v };
        v
    } }
}
