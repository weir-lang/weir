// corpus.md §5.K.207 R-loan-pool-node-owns-an-arena-whose-backing-enters ❌ R-Loan: `destroy o` ends the node, which ends the arena it owns, whose chunks go back to `t`, whose `free` enters `q` while `r` borrows its state
// Found among generated programs, beside the self-hosted check, which told only of the same value destroyed by itself.
//~ ERROR R-Loan @20
//~ UNCHECKED outcome
effect Pk { tail op peek() -> &Int; tail op bump() -> Unit; }
struct W: destruct { a: Arena, n: Int }
handler Pp(n: Int, mut m: Int) for Pk { tail peek() { &self.n } tail bump() { self.m = 2 } }
handler Tl[up: Alloc, p: Pk] for Alloc region up {
    tail alloc(l: Layout) { p.bump(); up.alloc(l) }
    tail free(m: Mem[_]) { p.bump(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn main[al: Alloc]() -> Int {
    with q = Pp(1, 0) {
        with t = Tl[al, q] {
            let o = pool[al]();
            let app = arena[t]();
            let n = gen_new(o, W { a: app, n: 1 });
            let r = q.peek();
            destroy o;
            *r
        }
    }
}
