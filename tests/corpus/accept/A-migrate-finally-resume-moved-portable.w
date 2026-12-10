// corpus.md §5.O.5 A-migrate-finally-resume-moved-portable ✅ As R-migrate-finally-resume-moved with the body using no token after `park`

// The resumed body makes and reads its `Rc` on the thread `finally` moved to.
//~ OUTCOME value 1
effect Job {
    once op park() -> Unit;
    fallible op fail() -> Int;
}
handler J(mut q: Queue[Unit, once]) for Job {
    once park() cont k { push(self.q, k); 1 }
    fallible fail() { abort(2) }
    finally {
        with io = WorkStealing { io.readable() };
        let k = pop(self.q);
        let r = resume k(());
        drop_empty(self.q)
    }
}
fn main[alloc: Alloc, fr: Free]() -> Int {
    with j = J(queue()) {
        j.park();
        let r = rc[alloc](1);
        let v = *r;
        destroy r;
        v
    }
}
