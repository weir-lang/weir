// corpus.md §5.K.33 R-cont-pop-through-borrow-field ❌ R-ContCapture: a continuation popped from `r.q`, a queue reached through the field borrow `q: &mut Queue`, is not this code's
// (kills `src/check/places.rs:381:59: replace && with || in Checker<'p>::pure_place`) Owned storage is a local or `self` and owned fields through structs or one `Box` each; `r.q` is a field borrow, so what it holds is foreign and `resume k(())` is R-ContCapture, though `r` borrows `finally`'s own `self.q`.
//~ ERROR R-ContCapture @8
effect Park { once op park() -> Unit; }
struct R: forget { q: &mut Queue[Unit, once] }
handler Scheduler(mut q: Queue[Unit, once]) for Park {
    once park() cont k { event("parked"); push(self.q, k) }
    finally { let r = R { q: &mut self.q }; let k = pop(r.q); resume k(()); drop_empty(self.q) }
}
fn main() -> Unit {
    with s = Scheduler(queue()) { s.park(); event("resumed") }
}
