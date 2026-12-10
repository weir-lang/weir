// corpus.md §5.K.15 A-migrate-clause-field-unread ✅ A `tail` clause migrates without moving the handler's state; later code reads only the portable field `self.n`, never the non-portable field `self.c`, so neither field is reported

//~ OUTCOME value 2
struct Cell: forget affine { v: Int }
effect T { tail op t() -> Int; }
handler H(c: Cell, n: Int) for T shared { tail t() { with io = WorkStealing { io.readable() }; self.n } }
fn main() -> Int { with h = H(Cell { v: 1 }, 2) { h.t() } }
//| handler H(c: Cell, n: Int): shared for T { tail t() { with io = WorkStealing { io.readable() }; self.n } }
