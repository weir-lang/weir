// corpus.md §5.K.6 R-clause-moves-field ❌ W-Move

// A clause cannot move a non-linear field out of handler state either. A clause cannot move even a non-linear field out of handler state; it must borrow it.
//~ ERROR W-Move @8
struct Cnt: forget { n: Int }
fn eat(c: Cnt) -> Unit { () }
effect Nop { tail op nop() -> Unit; }
handler H(c: Cnt) for Nop { tail nop() { eat(self.c) } }
fn main() -> Unit { with h = H(Cnt { n: 0 }) { h.nop(); h.nop() } }
//| handler H(c: Cnt) for Nop { tail nop() { eat(self.c) } }
