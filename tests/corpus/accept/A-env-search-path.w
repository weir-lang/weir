// corpus.md §5.R.8 A-env-search-path ✅ W-Root clause 4: the environment opens nothing: in the simulated world the root's `Env` has no `PATH` (`Err(2)`), and `op_search_path` answers all the same, by the device's own search path (R-Path clause 11), which has no program there (`ENOENT`, 2)
//~ OUTCOME value 0
//~ TRACE no PATH, a search path, no program
fn check(got: Int, want: Int, ok: Str) -> Unit { if got == want { event(ok) } else { event("wrong") } }
fn main[sy: Sys, en: Env]() -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    check(match en.var(b"PATH", array_view_mut(&mut b)) { Ok(n) => 0, Err(e) => e }, 2, "no PATH");
    match sys_run[sy](op_search_path()) {
        Ok(path) => {
            event("a search path");
            check(match sys_run[sy](op_find_program(&path, b"sh")) { Ok(p) => { sys_run[sy](op_close(p)); 0 }, Err(e) => e }, 2, "no program");
            sys_run[sy](op_close(path));
            0
        },
        Err(e) => e
    }
}
