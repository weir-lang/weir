// corpus.md §5.F R-migrate-clause-frame-closure ❌ R-Migrate: R-migrate-clause-frame-backing with the body naming `s` once, in a perform inside a closure it calls twice Its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// Each call of `f` performs `s.yield_`, so the second runs `Twice`'s clause again above the first, in a chunk of `c`, the exclusive `Count`, and returns on another thread after `hop` (migration monitor). A perform inside a closure may run more than once (`walk::suspends_once`; decision 6601).
//~ ERROR R-Migrate @17
//~ UNCHECKED violation migration
handler Count[up: Alloc](mut n: Int) for Alloc region up {
    tail alloc(l: Layout) { self.n = self.n +% 1; up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn hop[mv: Io]() -> Unit { shield { mv.readable() } }
effect Yield { once op yield_(v: Int) -> Unit; }
handler Twice[al: Alloc](mut n: Int) for Yield {
    once yield_(v: Int) cont k { self.n = self.n +% v; resume k(()); () }
}
fn main[al: Alloc]() -> Int { with mv = WorkStealing {
    with c = Count[al](0) {
        with s = Twice[c](0) {
            let f = || -> Unit { s.yield_(1) };
            f();
            f();
            hop[mv]()
        }
    };
    0
} }
