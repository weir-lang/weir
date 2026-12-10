// corpus.md §5.K.8 R-clause-escape-skips-consume ❌ R-Linear

// A clause of the inner `with` throws to `Catch`, skipping `discard v` (linear monitor). `Esc`'s clause throws to `Catch` from inside the inner `with`, skipping `discard v`.
//~ ERROR R-Linear @12
//~ UNCHECKED violation linear
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
struct Tok: linear { n: Int }
effect Act { raise op op() -> !; }
handler Esc[t: Throw] for Act { raise op() { t.throw("esc") } }
fn main() -> Unit {
    let v = Tok { n: 1 };
    with c = Catch { with p = Esc[c] { if true { p.op() } else { () } }; discard v };
    ()
}
//| with c = Catch { with p = Esc[c] { if true { p.op() } else { () } }; discard v };
