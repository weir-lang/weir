// corpus.md §5.O.7 R-migrate-callback-handed-owner ❌ R-HandOut, R-Bound: an arena over the exclusive `Tr` handed through a clause's callback parameter to a closure that allocates, waits on `main`'s `WorkStealing`, then ends: the clause's pin holds what it hands the callback (decision 13640's executor form)
// `R`'s clause `run(a, g) { g(a) }` keeps nothing across its call of `g`, but the closure supplied holds its parameter across its own migration, entering `Tr` on the thread it moved to. In the clause the closure's held parameters are unknown, so the clause's pin for `g` holds what the call hands (decision 2180): `clause` needs a portable `mv`, and `main`'s `WorkStealing` is not (R-Bound, R-Migrate). Migration monitor. (kills `src/check/handlers.rs:3731:28: replace || with && in Checker<'p>::check_clause`, decision 13674)
//~ ERROR R-HandOut @7
//~ ERROR R-Bound @24
//~ UNCHECKED violation migration
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc](tag: Int) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Run { tail op run(a: Arena, g: fn(Arena) -> Int) -> Int; }
handler R(tag: Int) for Run shared { tail run(a: Arena, g: fn(Arena) -> Int) { g(a) } }
fn hop[mv: Io]() -> Unit { shield { mv.readable() } }
fn clause[al: Alloc, mv: Io]() -> Int {
    with p = P(1) {
        with t = Tr[al](0) {
            let a = arena[t]();
            with h = R(0) { h.run(a, |b: Arena| -> Int { with b { let x = rc[b.alloc](5); destroy x; }; hop[mv](); 0 }) }
        }
    }
}
fn main[al: Alloc]() -> Int { with mv = WorkStealing { clause[al, mv]() } }
