// corpus.md §5.L.3 R-pending-field-abort ❌ R-Edge

// Field `a` holds `l` while field `b` aborts (linear monitor). Field `a` holds `l` while field `b` aborts: the half-built literal is unwound with a linear value in it.
//~ ERROR R-Edge @13
//~ UNCHECKED violation linear
struct L: linear { x: Int }
struct P: linear { a: L, b: Int }
fn boom[t: Throw]() -> Int { t.throw("b") }
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn main() -> Int {
    with t = Catch {
        let l = L { x: 1 };
        let p = P { a: l, b: boom[t]() };
        discard p;
        1
    }
}
//| let p = P { a: l, b: boom[t]() };
