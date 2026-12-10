// corpus.md §5.K.152 R-sharedstate-struct-handle-field ❌ R-Spawn: a `shared` handler whose field is a plain struct holding a `Ref[home]` handle has a non-portable token, though its clause only reads
// R-SharedState clause 4 reads whether a token may go to another thread from the declaration: `W` is no `unsafe portable` struct, so its own fields are walked, and `n` is a handle into region storage a clause may write. Static only: `get` reads, value 1. (kills `src/check/index.rs` `replace && with || in Index::ref_regions_in`, under which `state_handles` walks only the type arguments of every named type, so `W`'s handle goes unseen)
//~ ERROR R-Spawn @39
// --- shared setup ---
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else {
                    break
                }
            }
        };
        slot_drop(self.s)
    }
}
// --- case ---
struct Node: forget copy { v: Int }
struct W: forget copy { n: Ref[home] Node }
effect E { tail op get() -> Int; }
handler H<r: region>(w: W[r]) for E shared {
    tail get() { self.w.n.v }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let n = alloc_ref(a, Node { v: 1 });
    with e = H(W { n: n }) {
        with t = Exec[th](slots[al]()) {
            t.spawn(|| -> Unit { let k = e.get(); });
            ()
        };
        e.get()
    }
}
