// corpus.md §5.L.3 R-pending-op-arg-abort ❌ R-Edge

// As R-pending-arg-abort with an op: `e.take(l, boom[t]())` (linear monitor). An op argument already evaluated is held while a later one aborts, as for a call.
//~ ERROR R-Edge @15
//~ UNCHECKED violation linear
struct L: linear { x: Int }
effect Take { tail op take(l: L, n: Int) -> Int; }
handler Taker for Take { tail take(l: L, n: Int) { discard l; n } }
fn boom[t: Throw]() -> Int { t.throw("b") }
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn main() -> Int {
    with t = Catch {
        with e = Taker {
            let l = L { x: 1 };
            e.take(l, boom[t]())
        }
    }
}
