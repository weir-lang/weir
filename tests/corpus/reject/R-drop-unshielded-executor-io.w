// corpus.md §5.K.3 R-drop-unshielded-executor-io ❌ R-Bound
// A-drop-shield-executor-io without the `shield`: the glue's `io.readable()` may be cancelled, an A edge out of drop glue (R-DropRow clause 4), so the glue's bound infers `readable: linear`, which `LocalExecutor`'s `once` clause does not satisfy (R-Bound at the call that supplies it). Unchecked, the executor cancels the glue's suspension and the unwind escapes the glue (cleanup-escape monitor). `main` calls `job` directly: the child it ran in before was incidental.
//~ ERROR R-Bound @12
//~ UNCHECKED violation cleanup-escape
struct Conn: destruct { id: Int } drop[io: Io] { io.readable(); event("closed") }
fn job[io: Io]() -> Unit {
    let c = Conn { id: 1 };
    io.readable() on_abort { destroy[io] c };
    destroy[io] c
}
fn main() -> Unit {
    with io = LocalExecutor { job[io]() }
}
