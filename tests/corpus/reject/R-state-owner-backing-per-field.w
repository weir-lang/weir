// corpus.md §5.P.2 R-state-owner-backing-per-field ❌ R-Bound a `finally` that holds the owner field over an exclusive backing across a wait Its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// As A-state-owner-backing-per-field with the roles swapped: `Ka`'s `finally` destroys the pool over the `shared` `Ts` and `Kb`'s holds the pool over the exclusive `Tr` across `hop()`, allocating through it after, so the `with` of `Kb` holds its constructor argument, whose backing `t` is not portable (decision 744).
//~ ERROR R-Bound @26
//~ UNCHECKED violation migration
effect E { tail op e() -> Unit; }
handler Tr[up: Alloc](tag: Int) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
handler Ts[up: Alloc] for Alloc region up shared {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn hop[mv: Io]() -> Unit { shield { mv.readable() } }
handler Ka(a: Pool) for E {
    tail e() { let g = gen_new(self.a, 5); () }
    finally { let m = self.a; destroy m }
}
handler Kb[mv: Io](b: Pool) for E {
    tail e() { () }
    finally { let n = self.b; hop[mv](); let g = gen_new(n, 6); destroy n }
}
fn two[al: Alloc, mv: Io]() -> Int { with s = Ts[al] { with t = Tr[al](0) { with ka = Ka(pool[s]()) { with kb = Kb[mv](pool[t]()) { kb.e(); ka.e(); 1 } } } } }
fn main[al: Alloc]() -> Int { with mv = WorkStealing { two[al, mv]() } }
