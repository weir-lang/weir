// corpus.md §5.K.208 R-explicit-drop-of-an-rc-a-body-parks-with ❌ W-ExplicitDrop: `j.park` may abort with `r` unguarded, the one fault: `finally` waits under a migrating handler, which has ended when it resumes the body, so no thread changes under the `Rc` (R-Migrate)
// Found by breaking the self-hosted check: with a mutant of `Judge::clauses` (migrate.weir) it told otherwise, and no other case showed it.
//~ ERROR W-ExplicitDrop @22
//~ UNCHECKED outcome
effect Job {
    once op park() -> Unit;
    fallible op fail() -> Int;
}
handler J(mut q: Queue[Unit, once]) for Job {
    once park() cont k { push(self.q, k); 0 }
    fallible fail() { 0 }
    finally {
        with io = WorkStealing { io.readable() };
        let k = pop(self.q);
        let r = resume k(());
        drop_empty(self.q)
    }
}
fn main[alloc: Alloc]() -> Int {
    with j = J(queue()) {
        let r = rc[alloc](1);
        j.park();
        destroy r;
        0
    }
}
