// corpus.md §5.K.155 A-loan-backing-handler-code-ended ✅ R-loan-backing-handler-code's neighbour: the borrow ends before the backing runs, the arena is over the root's `Alloc`, or `p` is a `shared` instance
// Decision 2962. `KEnded` and `HoldEnded` read `*q` before the arena's backing runs, `Done` reads it before destroying `r`, `K` runs over the `shared` `S`, and `WG`'s glue destroys an arena over `al`, whose backing enters no instance (halts "done").
//~ OUTCOME halt "done"
effect Peek { tail op peek() -> &Int; }
handler P(n: Int, mut b: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
handler S(n: Int) for Peek shared { tail peek() { &self.n } }
effect Use { tail op u(x: Arena) -> Int; }
handler K[p: Peek] for Use { tail u(x: Arena) { let q = p.peek(); with x { let b = rc[x.alloc](5); destroy b }; *q } }
handler KEnded[p: Peek] for Use { tail u(x: Arena) { let q = p.peek(); let n = *q; with x { let b = rc[x.alloc](5); destroy b }; n } }
effect U { tail op u() -> Int; }
handler HoldEnded[p: Peek](a: Arena) for U { tail u() { 1 } finally { let q = p.peek(); let n = *q; let a = self.a; destroy a; () } }
struct WG: destruct { a: Arena } drop[p: Peek] { let q = p.peek(); let a = self.a; destroy a; let n = *q; () }
effect Q { linear op a() -> Unit; }
handler Done[f: Fatal, al: Alloc, p: Peek] for Q { linear a() cont k {
    let r = resume k(());
    let q = p.peek();
    let n = *q;
    destroy r;
    f.fatal("done")
} }
fn main[f: Fatal, al: Alloc]() -> Int {
    with p = P(1, 0) { with t = Tr[al, p] {
        let n1 = with k = KEnded[p] { k.u(arena[al]()) };
        let n2 = with s = S(1) { with ts = Tr[al, s] { with k = K[s] { k.u(arena[ts]()) } } };
        let a3 = arena[t](); with a3 { let b = rc[a3.alloc](5); destroy b };
        let n3 = with h = HoldEnded[p](a3) { h.u() };
        let a5 = arena[al](); with a5 { let b = rc[a5.alloc](5); destroy b };
        let w = WG { a: a5 };
        destroy[p] w;
        let d = with h = Done[f, al, p] { h.a(); let a4 = arena[t](); with a4 { let b = rc[a4.alloc](5); destroy b }; a4 };
        destroy d;
        n1 +% n2 +% n3
    } }
}
