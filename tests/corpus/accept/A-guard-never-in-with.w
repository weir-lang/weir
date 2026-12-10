// corpus.md §5.Q A-guard-never-in-with ✅ `handler Give for Try { fallible get() { abort(0) } }`, `let r = L {}; let v = with t = Give { let x = t.get() on_abort { pr.abort() }; discard r; x }; v`

// The abort crosses a guard of type `!` and would end at `t`'s `with`. The guard ends it: weir's unwind leaves the abort's flow dead, and the `with` joins
// only the body's path, which consumed `r`, so weir accepts. The program halts at `pr.abort()`. The proved checker (§9) let every crossing abort go on with what its
// guard left; that record still owned `r`, so the `with`'s join rejected it, until decision 800 ended a `!` guard's abort through a capability as weir does.
//~ OUTCOME halt "abort"
struct L: linear {}
effect Try { fallible op get() -> Int; }
handler Give for Try { fallible get() { abort(0) } }
fn main[pr: Process]() -> Int {
    let r = L {};
    let v = with t = Give { let x = t.get() on_abort { pr.abort() }; discard r; x };
    v
}
