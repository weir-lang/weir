// corpus.md §5.S.2 R-loan-received-handle-op-callback ❌ W-Type, R-Spawn: a clause receiving a by-value `SR { h: &Rc[heap] S2 }` hands an op a callback writing through `(*x.h).r`, then reads it (hole 7250)
// W-Type rejects the callback's write, an `&mut` reached through the `Rc` being read-only there (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported handing the callback to `q.run`: the clause's by-value parameter held a stand-in whose shared position lent, and the callback's write ended that loan. Unchecked, frozen-referent reports the read. spikes/r7100-entry/child/ row clause--opcb--1--unit--vRc.
//~ ERROR W-Type @13
//~ ERROR R-Spawn @20
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct SR: forget { h: &Rc[heap] S2 }
effect Run { tail op run(g: fn() -> Unit) -> Unit; }
handler RunH for Run { tail run(g: fn() -> Unit) { g() } }
effect Poke { tail op poke(x: SR) -> Int; }
handler HP for Poke {
    tail poke(x: SR) {
        with q = RunH() { q.run(|| -> Unit { *(*x.h).r = 5; }) };
        *(*x.h).r
    }
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let v = with c = HP { c.poke(SR { h: &b }) };
    destroy b;
    v
}
