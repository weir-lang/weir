// corpus.md §5.K.14 R-discard-boxed-queue-holder ❌ R-Linear

// `discard` of a box of a linear struct holding a queue abandons the continuations it may hold. (kills `src/check/index.rs:189:13: delete match arm Ty::Boxed(_, t) in Index<'p>::owns_cont_in`; `src/check/index.rs:190:13: delete match arm Ty::Named(n, _) in Index<'p>::owns_cont_in`)
//~ ERROR R-Linear @10
//~ UNCHECKED violation resume
effect Park { once op park() -> Unit; }
struct W: linear { q: Queue[Unit, once] }
handler Sched[a: Alloc](mut q: Queue[Unit, once]) for Park {
    once park() cont k { push(self.q, k) }
    finally { let q = self.q; let b = new[a] W { q: q }; discard b }
}
fn main[a: Alloc]() -> Unit { with s = Sched[a](queue()) { s.park() } }
//| effect Park { once op park() -> Unit; }
//| struct W: linear { q: Queue[Unit, once] }
//| handler Sched[a: Alloc](q: Queue[Unit, once]) for Park {
//|     once park() cont k { push(self.q, k) }
//|     finally { let q = self.q; let b = new[a] W { q: q }; discard b }
//| }
//| fn main[a: Alloc]() -> Unit { with s = Sched[a](queue()) { s.park() } }
