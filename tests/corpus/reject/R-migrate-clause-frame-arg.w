// corpus.md §5.F R-migrate-clause-frame-arg ❌ R-Migrate: R-migrate-clause-frame-backing with the body naming `s` once, as the capability argument of a call that performs twice Its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// `twice` performs `y.yield_` twice on `s`, so its second perform runs `Twice`'s clause again above the first, in a chunk of `c`, the exclusive `Count`, and returns on another thread after `hop` (migration monitor). Only a perform named once suspends once: any other mention may suspend more often (`walk::suspends_once`; decision 6601).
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
fn twice[y: Yield]() -> Unit { y.yield_(1); y.yield_(2) }
fn main[al: Alloc]() -> Int { with mv = WorkStealing {
    with c = Count[al](0) { with s = Twice[c](0) { twice[s](); hop[mv]() } };
    0
} }
