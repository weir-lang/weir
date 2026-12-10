// corpus.md §5.L.3 R-pending-with-result-abort ❌ R-Edge

// `finally` throws while the `with` holds the body's linear result (linear monitor). `finally` throws while the `with` holds the body's linear result, which the unwind loses.
//~ ERROR R-Edge @12
//~ UNCHECKED violation linear
struct L: linear { x: Int }
effect E { tail op ping() -> Unit; }
handler H[t: Throw] for E { tail ping() { () } finally { t.throw("f") } }
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn main() -> Int {
    with t = Catch {
        let l = with h = H[t] { L { x: 1 } };
        discard l;
        1
    }
}
//| handler H[t: Throw] for E { tail ping() { () } finally { t.throw("f") } }
//| let l = with h = H[t] { L { x: 1 } };
