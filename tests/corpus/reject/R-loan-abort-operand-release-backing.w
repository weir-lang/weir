// corpus.md §5.K.4 R-loan-abort-operand-release-backing ❌ R-HandOut, R-Loan, R-Loan: an op that aborts destroys its own operand there, and the release of the tracked arena that operand is or holds performs, through the arena's backing, on an instance whose state a live value borrows
// A stale `gen_set` (R-Edge clause 11) and an aborting `new` (clause 2) each destroy the value they own where they abort (decision 759); releasing it gives `t`'s chunk back through `tr`, whose `free` performs on `p` while `v` borrows `p`'s state. The check enters `t`'s backing at the op, as `destroy` does (decision 841). Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @27
//~ ERROR R-Loan @39
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
handler CatchPanic for Panic { raise panic(m: Str) { event("caught") } }
handler Refuse for Alloc { fallible alloc(l: Layout) { abort(0) } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
struct Node: forget copy { v: Int }
struct H: destruct { t: Tracked[Int] }
fn stale[al: Alloc, pr: Panic]() -> Int {
    with p = P(1) { with tr = Tr[al, p] {
        let q = pool[al]();
        let g: Gen[q] Tracked[] = gen_new(q, tracked_arena[al]());
        let g2 = g;
        let back = gen_free[pr](q, g);
        let t = tracked_arena[tr]();
        let r = alloc_ref(t, Node { v: 1 });
        let v = p.peek();
        with pn = CatchPanic { let old = gen_set[pn](g2, t); destroy old };
        let x = *v;
        destroy back;
        destroy q;
        x
    } }
}
fn alloc[al: Alloc]() -> Int {
    with p = P(1) { with tr = Tr[al, p] {
        let t: Tracked[Int] = tracked_arena[tr]();
        let r = alloc_ref(t, 1);
        let v = p.peek();
        let y = with a = Refuse { let b = new[a] H { t: t }; loop {} };
        y +% *v
    } }
}
fn main[al: Alloc, pr: Panic]() -> Int { stale[al, pr]() +% alloc[al]() }
