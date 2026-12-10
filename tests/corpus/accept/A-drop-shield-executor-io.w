// corpus.md §5.K.3 A-drop-shield-executor-io ✅ R-DropRow
// Async drop on the executor's own `Io` (advrev2 finding 16): `Conn`'s glue waits on `io.readable()`, a `once` op, under `shield`, so it takes no A edge (R-DropRow clause 5) and the glue's bound keeps `readable: once`, which `LocalExecutor` supplies. The body's own `io.readable()` stays cancellable: where the executor cancels it, the guard's `destroy[io] c` runs the glue, which suspends on the same executor and closes (`closed`) before the cancel halts. Before decision 633 glue bounds started with no A edge on any op, so this was R-Bound (`readable: linear` required). `job` ran as a nursery child, a vehicle: it runs as the executor's body.
//~ OUTCOME value ()
//~ TRACE closed
//~ OUTCOMES value () | halt "the executor cancelled the task"
struct Conn: destruct { id: Int } drop[io: Io] { shield { io.readable() }; event("closed") }
fn job[io: Io]() -> Unit {
    let c = Conn { id: 1 };
    io.readable() on_abort { destroy[io] c };
    destroy[io] c
}
fn main() -> Unit {
    with io = LocalExecutor { job[io]() }
}
//| struct Conn { id: Int } drop with Io { shield { Io.readable() }; event("closed"); }
//| fn job() with Io { let c = Conn { id: 1 }; Io.readable(); }
