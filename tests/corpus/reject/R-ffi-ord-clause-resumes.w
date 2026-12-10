// corpus.md §5.V R-ffi-ord-clause-resumes ❌ R-Bound
// An `Ord<T>` capability reaches `extern "C"` through a comparator closure; its `tail` clause `cmp` resuming a parked continuation carries the resumed body's A edge (`resume_eff`), so R-Bound rejects the `with` whose body may abort across the foreign frame (foreign-unwind monitor).
//~ ERROR R-Bound @26
//~ UNCHECKED violation foreign-unwind
effect Ord<T> { tail op cmp(a: &T, b: &T) -> Int; }
effect Park { linear op park() -> Unit; tail op kick() -> Unit; }
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
extern "C" fn sort_c(f: fn() -> Int) -> Int { f() }
fn run_sort<T: copy>[o: Ord<T>](x: T) -> Int {
    let f = || -> Int { o.cmp(&x, &x) };
    sort_c(f)
}
handler ResumeOrd[s: Park] for Ord<Int> {
    tail cmp(a: &Int, b: &Int) { s.kick(); *a -% *b }
}
handler Sched(mut q: Queue[Unit, linear]) for Park {
    linear park() cont k { push(self.q, k) }
    tail kick() { let k = pop(self.q); resume k(()) }
    finally[s] {
        with o = ResumeOrd[s] { let r = run_sort<Int>[o](1); () };
        drop_empty(self.q)
    }
}
fn main() -> Unit {
    with t = Catch {
        with s = Sched(queue()) { s.park(); if true { t.throw("boom") } else { () } }
    }
}
