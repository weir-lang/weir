// corpus.md §5.S.1 A-spawn-callee-writes-after-the-scope-of-a-callees-task ✅ R-Spawn: a function given a scope and a capability forks a task that enters it, and its caller writes what that views once the scope ended (value 9)
// A-spawn-callee-writes-after-the-scope-of-a-callbacks-task by a function (decision 17117).
//~ OUTCOME value 9
// --- shared setup ---
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
    tail op open() -> Group;
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit;
    linear op join(g: &Group) -> Unit;
    tail op close(g: Group) -> Unit;
}
handler Loose(s: Slots[Unit, once]) for Tasks shared cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    tail open() { slot_group(self.s) }
    tail spawn_in(g: &Group, f: fn() -> Unit) { slot_push_ready(self.s, task_in(g, f)) }
    linear join(g: &Group) cont k { slot_group_join(self.s, g, k) }
    tail close(g: Group) { slot_group_close(self.s, g) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
struct Node: forget copy { v: Int }
effect Fork { tail op fork(f: held fn() -> Unit) -> Unit; }
handler Sc[t: Tasks portable migrates cross](g: Group) for Fork shared cross {
    tail fork(g: fn() -> Unit) { t.spawn_in(&self.g, g) }
    finally { t.join(&self.g); t.close(self.g) }
}
effect Peek { tail op peek() -> Int; }
handler S(v: &Node) for Peek shared { tail peek() { (*self.v).v } }
// --- case ---
fn leaves[k: Fork inside(c), c: Peek portable]() -> Unit { k.fork(|| -> Unit { let n = c.peek(); () }) }
fn run<q: region>[t: Tasks, p: Peek portable](y: Ref[q] Node) -> Unit {
    with k = Sc[t](t.open()) { leaves[k, p]() };
    y.v = 9
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with t = Loose(slots[al]()) { with s = S(&*y) { run[t, s](y) } };
    y.v
}
