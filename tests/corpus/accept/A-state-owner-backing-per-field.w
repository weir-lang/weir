// corpus.md §5.P.2 A-state-owner-backing-per-field ✅ a `finally` that holds its owner field across a wait holds only its own handler's constructor argument
// Handler code sees its fields as parameters (decision 744): `Kb`'s `finally` destroys the pool over the exclusive `Tr` before any wait and `Ka`'s holds the pool over the `shared` `Ts` across `hop()`, so the `with` of `Ka` holds only its own argument, as a call holds only a callee's held parameters. A handler has one owner field (R-Home clause 15), so the two pools are two handlers'. Value 1. R-state-owner-backing-per-field holds `Tr`'s instead.
//~ OUTCOME value 1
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
fn hop() -> Unit { with w = WorkStealing { w.readable() } }
handler Ka(a: Pool) for E {
    tail e() { () }
    finally { let n = self.a; hop(); let g = gen_new(n, 6); destroy n }
}
handler Kb(b: Pool) for E {
    tail e() { let g = gen_new(self.b, 5); () }
    finally { let m = self.b; destroy m }
}
fn two[al: Alloc]() -> Int { with s = Ts[al] { with t = Tr[al](0) { with ka = Ka(pool[s]()) { with kb = Kb(pool[t]()) { kb.e(); ka.e(); 1 } } } } }
fn main[al: Alloc]() -> Int { two[al]() }
