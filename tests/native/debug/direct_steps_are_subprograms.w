// A step function's direct step (`mir::Direct`), which calls the step function, is a subprogram
// too, as is C `main`, and clang accepts the module's debug metadata.
// Replaces tests/native/debug.rs `direct_steps_are_subprograms`.
effect Yield { linear op yield_(v: Int) -> Unit; tail op total() -> Int; }
handler Sum(mut n: Int, mut q: Queue[Unit, linear]) for Yield {
    linear yield_(v: Int) cont k { self.n = self.n +% v; push(self.q, k); let j = pop(self.q); resume j(()) }
    tail total() { self.n }
    finally { drop_empty(self.q) }
}
fn even[y: Yield, a: Alloc](i: Int) -> Unit { if i > 0 { y.yield_(i); odd[y, a](i -% 1) } else { () } }
fn odd[y: Yield, a: Alloc](i: Int) -> Unit { if i > 0 { y.yield_(i); even[y, a](i -% 1) } else { () } }
fn main[a: Alloc]() -> Int { with s = Sum(0, queue()) { even[s, a](4); s.total() } }

//> outcome: value 10
//> trace:
