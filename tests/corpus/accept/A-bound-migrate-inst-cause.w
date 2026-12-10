// corpus.md §5.K.17 A-bound-migrate-inst-cause ✅ `Sched[t]` migrates only through `t` (policy `any`, no pinned op)

// `g` narrows `t` to `any`, which `Catch` satisfies. Outcome value 1. (decision 126 mutation pass; kills `CapInfo::cause`'s `any` arm; `sig_why`'s policy test and raise/terminal filter; `clause_precheck`'s `pinned`)
//~ OUTCOME value 1
//~ TRACE caught
effect LPark { linear op lpark() -> Unit; }
handler Napper for LPark { linear lpark() cont k { resume k(()) } }
effect Sk { once op park() -> Unit; }
handler Sched[t: Throw] for Sk { once park() cont k { cancel k; t.throw("c") } }
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
fn g[t: Throw]() -> Unit {
    with n = Napper { with s = Sched[t] { s.park(); n.lpark() } }
}
fn main() -> Int { with c = Catch { g[c]() }; 1 }
