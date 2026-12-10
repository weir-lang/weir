// corpus.md §5.K.59 R-unwind-guard-break-path-dropped ❌ R-OnAbort: a guard `break`s out of its loop after consuming `x`: the exit that guard run starts is not carried to the loop
// A guard may not exit (R-OnAbort); `unwind` runs it on the abort path and drops the structured exit it records, so the loop's `break 0` path, on which `x` is consumed and not re-made, does not reach the `discard x` after it. Cleanup-escape monitor. (kills `src/check/edges.rs:1193:9: delete state.exits.clear(); [stmt.delete_call]`)
//~ ERROR R-OnAbort @11
//~ UNCHECKED violation cleanup-escape
handler Catch for Throw { raise throw(m: Str) { 1 } }
struct L: linear {}
fn main() -> Int {
    let x = L {};
    let r = loop {
        with t = Catch {
            t.throw("e") on_abort { discard x; break 0 };
            2
        };
        x = L {};
        break 1
    };
    discard x;
    r
}
