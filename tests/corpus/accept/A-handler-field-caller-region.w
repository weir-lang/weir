// corpus.md §5.K.33 A-handler-field-caller-region ✅ R-Home: a handler field typed with `caller` is the installer's `_`, as in a function's signature: `go`'s `with` installs `H(None<Ref[_] P>)`, and the clause reads the field as its own `_` (value 1)
// (bug: `check_with` fixed no slot for a field's `caller`, so no `with` could install such a handler, while its declaration and body accepted it; the `with` now reads its fields' regions as a call reads a signature's, `CallSlots::Signature`. Also kills `state_fields`'s `ty` deletion: the clause sees the field's `caller` as `_` only through it)
//~ OUTCOME value 1
struct P: forget { x: Int }
effect Get { tail op get() -> Int; }
handler H(k: Option<Ref[caller] P>) for Get { tail get() { let y: Option<Ref[_] P> = self.k; 1 } }
fn go() -> Int { with g = H(None<Ref[_] P>) { g.get() } }
fn main() -> Int { go() }
