// corpus.md §5.L.5 R-cont-other-op-resume ❌ W-Type

// A `get` clause pops a continuation `num` parked (`Queue[Int, once]`) and resumes it with a `Str`.
//~ ERROR W-Type @8
//~ UNCHECKED ill-formed
effect Two { once op get() -> Str; once op num() -> Int; }
handler Sched[al: Alloc](mut q: Queue[Int, once]) for Two {
    once get() cont k { resume k("a"); let j = pop(self.q); resume j("oops") }
    once num() cont k { push(self.q, k) }
    finally { drop_empty(self.q) }
}
fn main[al: Alloc]() -> Unit {
    with s = Sched[al](queue()) { let a = s.get(); let n = s.num(); let z = n +% 1; () }
}
