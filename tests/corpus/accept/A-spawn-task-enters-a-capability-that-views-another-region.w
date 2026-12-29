// corpus.md §5.K.17 A-spawn-task-enters-a-capability-that-views-another-region ✅ the same, but the parent writes a node of another region (decision 17063)
//~ OUTCOME value 1
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads local](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) } tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) } finally {
        par[th] i in 0..2 { loop { if slot_next(self.s) {
            let k = slot_take(self.s);
            resume k(());
            slot_done(self.s)
        } else { break } } };
        slot_drop(self.s)
    }
}
struct Node: forget copy { v: Int }
effect Peek {
    tail op peek(o: &Node) -> Int;
}
handler S(v: &Node) for Peek shared {
    tail peek(o: &Node) { (*o).v +% (*self.v).v }
}
fn main[th: Threads, al: Alloc]() -> Int { let a = arena[al](); let b = arena[al](); let y = alloc_ref(a, Node { v: 1 }); let x = alloc_ref(b, Node { v: 1 }); with s = S(&*y) { with t = Exec[th](slots[al]()) { t.spawn(|| -> Unit { let m = Node { v: 3 }; let k = s.peek(&m); () }); t.yield_now(); x.v = 9 } }; y.v }