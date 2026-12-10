// corpus.md §5.O.7 A-migrate-callback-held-clause-portable ✅ `tail run(g: fn() -> Unit) { let a = 1; let p = &a; g(); *p }` performed with a closure that suspends on `WorkStealing`

// What the clause holds across its callback argument may move. Value 1. A clause holds a borrow of its own `Int` local across its call of its callback argument: that may move, so a migrating closure is admitted.
//~ OUTCOME value 1
effect Run { tail op run(g: fn() -> Unit) -> Int; }
handler R for Run shared { tail run(g: fn() -> Unit) { let a = 1; let p = &a; g(); *p } }
fn main() -> Int { with io = WorkStealing { with h = R { h.run(|| -> Unit { io.readable() }) } } }
