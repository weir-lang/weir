// corpus.md §5.O.2 R-clause-portable-callback-task ❌ R-Envelope: a `once` clause runs its capturing `portable` callback in a task of a Δ_inst `Tasks` on a scope it installs and joins the task before its `resume`. A clause's callback parameter takes no edge in a task and the perform site's closure may take {A, S}, so this safe program is refused, a precision cost whose written form declares the callback `within edges {}`, A-clause-portable-callback-task-limited (decisions 13071, 13746)
// Was A-clause-portable-callback-spawn (decision 3668): the task ends before the clause's block does, while the perform site's frame, whose `y` the callback borrows, is alive; `y: Int` is portable storage. No caller sees the clause to check the closure supplied against the task's executor (R-Held clause 8), and the op's own envelope admits {A, S}: unchecked it ends in value 1 with trace `child` on every path, so the refusal is the rule's cost (decision 13560). Handing the perform site's capturing callback to a task has a written form, A-clause-held-callback-group-forwarder: the op declares it `held` and the handler forwards it to its Δ_inst `Tasks` through a `Group` field (R-Held clause 1), joined in the handler's `finally`. That form does not fit this clause, which joins the task before its `resume`: its form is the op declaring the callback `within edges {}` (R-Envelope clauses 11, 12; A-clause-portable-callback-task-limited). R-clause-portable-callback-raise is its neighbour.
// --- shared setup ---
effect Tasks {
    tail op open() -> Group;
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit;
    linear op join(g: &Group) -> Unit;
    tail op close(g: Group) -> Unit;
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail open() { slot_group(self.s) }
    tail spawn_in(g: &Group, f: fn() -> Unit) { slot_push_ready(self.s, task_in(g, f)) }
    linear join(g: &Group) cont k { slot_group_join(self.s, g, k) }
    tail close(g: Group) { slot_group_close(self.s, g) }
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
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
            if slot_joined_parked(self.s) {
                let k = slot_take_joined_parked(self.s);
                cancel k
            } else if slot_parked(self.s) {
                let k = slot_take_parked(self.s);
                cancel k
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
effect Fork {
    tail op fork(f: held fn() -> Unit) -> Unit;
}
handler Scope[t: Tasks portable migrates cross](g: Group) for Fork shared cross {
    tail fork(f: fn() -> Unit) { t.spawn_in(&self.g, f) }
    finally { t.join(&self.g); t.close(self.g) }
}
// --- case ---
//~ ERROR R-Envelope @62
effect E { once op go(f: fn() -> Int portable) -> Unit; }
handler H[t: Tasks portable migrates cross] for E shared {
    once go(f: fn() -> Int portable) cont k { with s = Scope[t](t.open()) { s.fork(|| -> Unit { let v = f(); event("child"); () }) on_abort { cancel k }; () }; resume k(()) }
}
fn main[th: Threads, al: Alloc]() -> Int {
    with t = Exec[th](slots[al]()) {
        with h = H[t] { { let y = 3; h.go(|| -> Int { y }) }; () }
    };
    1
}
