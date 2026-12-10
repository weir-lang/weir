// corpus.md §5.W.18 A-task-local-held-record-beside-write ✅ R-Spawn clause 21: a clause of `Own` resumes inside a `local` handler `Lazy` whose op is handed a `held` closure reading through `Own`'s field, and the `with` body writes what that field borrows
// `Lazy` is not `cross`, so R-Held lets it neither make a task of `f` nor hand it on: its `held` record is not elsewhere and never runs, and nothing reads `r` beside the body's write (decision 13510; review r13000-review-del, its `beside_local_task.w`). Value 5, empty trace.
//~ OUTCOME value 5
//~ TRACE
effect Fork {
    tail op fork(f: held fn() -> Unit) -> Unit;
}
struct Node: forget copy { v: Int }
effect E { once op wait() -> Unit; }
handler Lazy for Fork {
    tail fork(f: fn() -> Unit) { () }
}
handler Own<q: region>[al: Alloc](r: &Ref[q] Node) for E shared strict cross {
    once wait() cont k {
        let p = self.r;
        with g = Lazy {
            g.fork(|| -> Unit { let x = (*p).v; if x == 5 { event("saw5") } else { event("saw1") } });
            resume k(())
        }
    }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    let r2 = r;
    with e = Own[al](&r) {
        e.wait();
        r2.v = 5
    };
    r.v
}
