// corpus.md §5.K.196 R-mut-gate-box-cell-linear ❌ R-Linear: a boxed descriptor, `new[al] (d)`, is never consumed; unchecked, what its scope's exit gives up is linear, which the linear monitor judges before the box's own destruction
// (kills `src/interp/drop.rs:281:21: delete match arm Some(Monitor::Linear) in M<'a, 'p, 't>::unmet`, as of 84896eb4, under which the boxed cell owed its destruction first and the violation was explicit-drop's)
//~ ERROR R-Linear @7
//~ UNCHECKED violation linear
fn main[al: Alloc, sy: Sys]() -> Int {
    match sys_run[sy](op_cwd()) {
        Ok(d) => { let b = new[al] (d); 1 },
        Err(e) => 0
    }
}
