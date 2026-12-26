// corpus.md §5.K.208 R-explicit-drop-of-an-out-arguments-owner-overwritten ❌ W-ExplicitDrop: `init` fills its `out` parameter whole, so each call drops the arena that `o` holds without a `destroy`; the backing whose `free` borrows `p` is read by nobody meanwhile
// Found by breaking the self-hosted check: with a mutant of `Answering.at` (escape.weir) it told otherwise, and no other case showed it.
//~ ERROR W-ExplicitDrop @20
//~ ERROR W-ExplicitDrop @21
//~ UNCHECKED outcome
struct Op: forget { a: Arena, n: Int }
fn mk[b: Alloc]() -> Arena { let a = arena[b](); a }
effect Peek { tail op peek() -> &Int; }
handler P(n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn init[b: Alloc](x: &out Op) -> Unit { x.a = mk[b](); x.n = 1 }
fn main[al: Alloc]() -> Int {
    with p = P(1) {
        with b = Tr[al, p] {
            let o = Op { a: mk[b](), n: 3 };
            init[al](&mut o);
            init[al](&mut o);
            0
        }
    }
}
