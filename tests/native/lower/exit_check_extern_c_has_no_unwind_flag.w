// Exit check 6, `extern`: an `extern "C"` function returns its value alone, so its call sites test
// no unwind flag, while a `"C-unwind"` one whose callback may unwind keeps the `{ ptr, τ }` flag
// pair (core.md §1.3, decision 188).
// Replaces tests/native.rs `exit_check_extern_c_has_no_unwind_flag`.
extern "C" fn add_c(a: Int, b: Int) -> Int with {} { a +% b }
extern "C-unwind" fn run_cu(x: Int, cb: fn(Int) -> Int) -> Int { cb(x) }
handler CatchPanic for Panic { raise panic(m: Str) { event("caught") } }
fn main() -> Unit {
    with cp = CatchPanic {
        let s = add_c(20, 22);
        let r = run_cu(s, |n: Int| -> Int { if n > 100 { cp.panic("big") } else { n +% 1 } });
        ()
    }
}

//> outcome: value ()
//> trace:
