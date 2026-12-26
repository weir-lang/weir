// A `with` inside a recursive function: its instance is keyed by the handler and what it is
// supplied, not by installation, or monomorphisation never terminates; each abort still finds its
// own `with` by frame pointer.
// Replaces tests/native.rs `recursive_with_instantiates_once`.
effect Counter { tail op tick() -> Int; }
handler Count(mut n: Int) for Counter { tail tick() { self.n = self.n +% 1; self.n } }
handler Catch for Throw { raise throw(m: Str) { event(m); 0 } }
fn rec[c: Counter, t: Throw](d: Int) -> Int {
    if d == 0 { if coin() { t.throw("deep") } else { c.tick() } } else {
        with k = Count(d +% 10) { with u = Catch { rec[k, u](d -% 1) } +% c.tick() }
    }
}
fn main() -> Int { with c = Count(0) { with t = Catch { rec[c, t](3) } } }

//> outcome: value 40
//> trace:
