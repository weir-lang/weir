// corpus.md §5.K.4 A-held-owner-released ✅ R-Owner: an arena a struct, an enum's payload or an array holds goes back through its backing where the holder is dropped
// Clause 10: a scope's end, a by-value parameter's, a statement's value, an overwritten value, a handler's state and an operand an abort abandons. Each `free` is traced, in declaration order inside one holder; a holder moved out, or destroyed, releases nothing more (decision 15980).
//~ OUTCOME value 7
//~ TRACE struct, enum, one, two, eat, param, statement, old, stored, new, state, out, operand, moved, destroyed
handler Bk[up: Alloc](n: Str) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { event(self.n); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Ex { raise op boom() -> !; }
handler Catch for Ex { raise boom() { 7 } }
effect E { tail op e() -> Unit; }
struct Q: forget copy { x: Int }
struct Op: forget { a: Arena, n: Int }
enum En: forget { One(Int, Op), Zero }
handler K(o: Op) for E { tail e() { () } }
fn mk[b: Alloc]() -> Op { let a = arena[b](); let r = alloc_ref(a, Q { x: 1 }); Op { a: a, n: 1 } }
fn eat(o: Op) -> Unit { event("eat") }
fn two(o: Op, n: Int) -> Int { n }
fn main[al: Alloc]() -> Int {
    with b = Bk[al]("struct") { let o = mk[b](); () };
    with b = Bk[al]("enum") { let o = One(1, mk[b]()); () };
    with b = Bk[al]("one") { with c = Bk[al]("two") { let o = [mk[b](), mk[c]()]; () } };
    with b = Bk[al]("param") { eat(mk[b]()) };
    with b = Bk[al]("statement") { mk[b](); () };
    with b = Bk[al]("old") { with c = Bk[al]("new") { let o = mk[b](); o = mk[c](); event("stored") } };
    with b = Bk[al]("state") { with k = K(mk[b]()) { k.e() }; event("out") };
    let n = with b = Bk[al]("operand") { with c = Catch { two(mk[b](), c.boom()) } };
    with b = Bk[al]("moved") { let o = mk[b](); let p = o; () };
    with b = Bk[al]("destroyed") { let o = mk[b](); destroy o; () };
    n
}
