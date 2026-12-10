// corpus.md §5.L.5 R-migrate-resume ❌ R-Migrate; Core W reports R-Bound

// The resumed body suspends on `WorkStealing`, which migrates the clause frame holding `r` (migration monitor). Core W reports R-Bound (decision 125): the clauses are checked once, inference narrows the bound that would remove the error, and R-Bound is at the `with` whose capability or body does not satisfy the handler's bounds. The resumed body suspends on `WorkStealing`, which migrates the task with the clause frame that resumed it, holding `r`.
//~ ERROR R-Bound @9
//~ UNCHECKED violation migration
effect Act { once op op() -> Unit; }
handler H[al: Alloc, fr: Free] for Act shared { once op() cont k { let r = rc[al](1); resume k(()); let z = *r; destroy r; () } }
fn main[al: Alloc, fr: Free]() -> Unit {
    with io = WorkStealing { with c = H[al, fr] { c.op(); io.readable(); () } }
}
//| handler H[al: Alloc, fr: Free]: shared for Act { once op() cont k { let r = rc[al](1); resume k(()); let z = *r; destroy r; () } }
//| with io = WorkStealing { with c = H[al, fr] { c.op(); io.readable(); () } }
