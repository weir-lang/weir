// corpus.md §5.K.208 R-bound-unpinned-of-a-clause-that-holds-an-rc ❌ R-Bound: `R`'s `run` holds an `Rc` across the call of `g`, so it pins the task, and `helper` asks a `Run` that does not
// Found by breaking the self-hosted check: with a mutant of `said_by` (supply.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Bound @8
//~ UNCHECKED violation migration
effect Run { linear op run(g: fn() -> Unit) -> Int; }
handler R[alloc: Alloc, fr: Free] for Run shared { tail run(g: fn() -> Unit) { let r = rc[alloc](1); g() on_abort { destroy r }; destroy r; 0 } }
fn helper[h: Run unpinned, io: Io migrates]() -> Int { h.run(|| -> Unit { io.readable() }) }
fn main[alloc: Alloc, fr: Free]() -> Int { with io = WorkStealing { with h = R[alloc, fr] { helper[h, io]() } } }
