// corpus.md §5.L.2 R-free-clause-throws ❌ R-Conform; Core W reports R-Bound

// Reclaiming `b` performs `free` on `BadFree`, whose clause throws: the abort escapes drop glue (cleanup-escape monitor). Core W reports R-Bound (decision 125): the clauses are checked once, inference narrows the bound that would remove the error, and R-Bound is at the `with` whose capability or body does not satisfy the handler's bounds.
//~ ERROR R-Bound @10
//~ UNCHECKED violation cleanup-escape
struct P: forget { x: Int }
handler Catch for Throw { raise throw(m: Str) { 0 } }
handler BadFree[up: Free, t: Throw] for Free region up { tail free(p: Mem[_]) { discard p; t.throw("x") } }
fn main[alloc: Alloc, fr: Free]() -> Int {
    with t = Catch { with f = BadFree[fr, t] { let b = new[alloc] P { x: 1 }; destroy b; 1 } }
}
//| handler BadFree[up: Free, t: Throw] for Free in up { tail free(p: Mem) { t.throw("x") } }
//| with t = Catch { with f = BadFree[fr, t] { let b = new[alloc] P { x: 1 }; destroy b; 1 } }
