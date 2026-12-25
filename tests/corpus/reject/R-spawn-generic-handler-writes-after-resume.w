// corpus.md §5.S.1 R-spawn-generic-handler-writes-after-resume ❌ R-Spawn: a clause generic in `S` writes behind its op's argument after its `resume`, at the exit of the `with`, beside a task the body forked since
// The perform charged the write where it stood, before the task; the exit runs it again beside the task (R-Spawn clause 13, decision 16500). Unchecked: violation data-race.
//~ ERROR R-Spawn @46
//~ UNCHECKED violation data-race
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
effect Cell<S> { tail op bump(s: &S) -> Unit; }
handler RefCell for Cell<Ref[_] Node> { tail bump(s: &Ref[_] Node) { (**s).v = 9 } }
canon Cell<Ref[_] Node> = RefCell;
effect Put<S> { once op put(s: S) -> Unit; }
handler Late<S: forget portable owned canon(Cell)>[al: Alloc] for Put<S> {
    once put(s: S) cont k {
        resume k(());
        with c = canon Cell<S> { c.bump(&s) };
        forget s
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with t = Exec[th](slots[al]()) {
        t.yield_now();
        with g = Late<Ref[a] Node>[al]() {
            g.put(y);
            t.spawn(|| -> Unit { let i = 0; loop { if i == 9 { break } else { i = i +% y.v } } })
        }
    };
    y.v
}
