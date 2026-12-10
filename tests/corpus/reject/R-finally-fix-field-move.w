// corpus.md §5.K.1 R-finally-fix-field-move ❌ R-NoMove `finally` moving a `fix` field out of `self`

// `finally` owns `self`'s fields as nodes, and moving one out is a move like a local's, so a `fix` field cannot be moved after construction, as `let q = p` of a `fix` local cannot (R-fix-move). The field's move went through its own routine, which never asked; one `move_out` serves both (decision 821). Static only: no monitor observes relocation.
//~ ERROR R-NoMove @7
struct F: forget fix { v: Int }
effect E { tail op get() -> Int; }
handler H(f: F) for E { tail get() { self.f.v } finally[c] { let x = self.f; forget x; () } }
fn main() -> Int {
    with h = H(F { v: 1 }) { h.get() }
}
