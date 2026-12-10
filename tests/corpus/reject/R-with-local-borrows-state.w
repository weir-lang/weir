// corpus.md §5.M.3 R-with-local-borrows-state ❌ R-Escape

// An outer local assigned a borrow of handler state inside the `with` outlives the state (object-liveness monitor).
//~ ERROR R-Escape @8
//~ UNCHECKED violation object-liveness
effect Peek { tail op peek() -> &Int; }
handler H(n: Int) for Peek { tail peek() { &self.n } }
fn main() -> Int { let x = 0; let r = &x; with h = H(1) { r = h.peek(); () }; *r }
