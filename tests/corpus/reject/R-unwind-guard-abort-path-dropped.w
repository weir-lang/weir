// corpus.md §5.K.59 R-unwind-guard-abort-path-dropped ❌ R-OnAbort: a guard aborts to an outer `with`: the abort path that guard run starts is not carried past the inner `with`
// A guard may not abort (R-OnAbort); `unwind` runs it on the abort path and drops what it records past its own target, so the outer `with` sees only paths that end (`t.throw` never returns, the guard's `u.throw` is not taken), and the linear `x` that path would leave unconsumed is not reported. Cleanup-escape monitor. (kills `src/check/edges.rs:1192:9: delete state.aborted.clear(); [stmt.delete_call]`)
//~ ERROR R-OnAbort @11
//~ UNCHECKED violation cleanup-escape
handler Catch for Throw { raise throw(m: Str) { 1 } }
struct L: linear {}
fn main() -> Int {
    let x = L {};
    with u = Catch {
        with t = Catch {
            t.throw("e") on_abort { u.throw("f"); };
            2
        }
    };
    7
}
