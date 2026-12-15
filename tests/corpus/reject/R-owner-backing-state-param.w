// corpus.md §5.K.61 R-owner-backing-state-param ❌ R-HandOut, R-Loan: a `with` whose state takes a parameter's pool enters, for its clause and `finally`, the backing the caller's argument brings: `g`'s summary says so, and the call enters `t` while `r` borrows `p`'s state
// `K`'s clause allocates through `self.nodes` and its `finally` releases it, both through the backing the constructor argument brought (decision 708). In `g` that argument is the parameter `q`, whose backing `g` does not see: the `with` found no backing and said nothing, so `g`'s summary had no `enters the backing of q` and `pools` called `g(q)` while `r` was live (accepted at d22c4ec2, `violation[receiver-loan]`). The `with` now finds its state's backings through `backing_reach`, which marks a parameter's owner for the summary as every other use of an owner does (decision 722). Receiver-loan monitor.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @23
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect E { tail op e() -> Unit; }
handler K(nodes: Pool) for E {
    tail e() { let g = gen_new(self.nodes, 5); () }
    finally { let n = self.nodes; destroy n }
}
fn g(q: Pool) -> Unit { with k = K(q) { k.e() } }
fn main[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let q = pool[t]();
        let r = p.peek();
        g(q);
        *r
    } }
}
