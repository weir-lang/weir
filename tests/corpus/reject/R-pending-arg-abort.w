// corpus.md §5.L.3 R-pending-arg-abort ❌ R-Edge

// `l` is moved into the first argument; the second aborts while the call holds it, and nothing consumes it (linear monitor).
//~ ERROR R-Edge @13
//~ UNCHECKED violation linear
struct L: linear { x: Int }
fn take(l: L, n: Int) -> Int { discard l; n }
fn boom[t: Throw]() -> Int { t.throw("b") }
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn main() -> Int {
    with t = Catch {
        let l = L { x: 1 };
        take(l, boom[t]())
    }
}
//| with t = Catch { let l = L { x: 1 }; take(l, boom[t]()) }
