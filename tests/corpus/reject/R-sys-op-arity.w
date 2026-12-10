// corpus.md §5.K.26 R-sys-op-arity ❌ W-Arity: `sys_run` takes its device op with every argument the op declares, so `op_close` with none is refused, and an unchecked run refuses it too
//~ ERROR W-Arity @5
//~ UNCHECKED ill-formed
fn main[sy: Sys]() -> Int {
    sys_run[sy](op_close());
    0
}
