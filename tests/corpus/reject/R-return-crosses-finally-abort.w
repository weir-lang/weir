// corpus.md §5.U R-return-crosses-finally-abort ❌ R-Edge
//~ ERROR R-Edge @12
//~ UNCHECKED violation linear

// `return L { x: 1 }` crosses `with h = H[t]`, whose `finally` throws to `t`: the returned linear value is held pending while `finally` runs, and the abort unwinds it unguarded (R-Edge).
struct L: linear { x: Int }
effect E { tail op ping() -> Unit; }
handler H[t: Throw] for E { tail ping() { () } finally { t.throw("f") } }
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn main() -> Int {
    with t = Catch {
        let f = || -> L { with h = H[t] { return L { x: 1 } } };
        let l = f();
        discard l;
        1
    }
}
