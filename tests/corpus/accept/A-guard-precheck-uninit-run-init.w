// corpus.md §5.K.59 A-guard-precheck-uninit-run-init ✅ R-Init: a guard reading a local the guarded expression initialises before its only abort point
// The guard's pre-check, on the state before the guarded expression, reads `a` uninitialised; the guard runs only at `g[t](n)`, where `a` is set, so the pre-check's R-Init is held back and dropped (R-OnAbort, R-Init). Value 4. (kills `replace frame.ran == 0 with true [cond.always_true]`, `delete ctx.guards[gi].ran += 1; [stmt.delete_assign]`, `replace 1 with 0 [literal.int_decrement]`, `replace += with *= in Checker<'p>::run_guard`)
//~ OUTCOME value 4
fn g[t: Throw](n: Int) -> Int { if n < 0 { t.throw("neg") } else { n } }
fn f[t: Throw](n: Int) -> Int {
    let a: Int = uninit;
    let m = { a = n; g[t](n) } on_abort { let z = a; };
    a +% m
}
fn main[t: Throw]() -> Int { f[t](2) }
