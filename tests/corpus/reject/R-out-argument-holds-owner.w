// corpus.md §5.K.7 R-out-argument-holds-owner ❌ W-ExplicitDrop: a local already holding an arena passed for an `&out` parameter: the callee, which takes it as unset, would release it at its first write
// The callee judges no release there and the caller saw none, so one ran under the caller's loan (decision 15985). A value that must be destroyed was refused before.
//~ ERROR W-ExplicitDrop @19
//~ UNCHECKED violation receiver-loan
struct Q: forget copy { x: Int }
struct Op: forget { a: Arena, n: Int }
fn mk[b: Alloc]() -> Arena { let a = arena[b](); let r = alloc_ref(a, Q { x: 1 }); a }
effect Peek { tail op peek() -> &Int; }
handler P(n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn init[b: Alloc](x: &out Op) -> Unit { x.a = mk[b](); x.n = 1 }
fn main[al: Alloc]() -> Int { with p = P(1) { with b = Tr[al, p] {
    let o = Op { a: mk[b](), n: 3 };
    let r = p.peek();
    init[al](&mut o);
    *r
} } }
