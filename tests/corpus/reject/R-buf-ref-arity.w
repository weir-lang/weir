// corpus.md §5.W.4 R-buf-ref-arity ❌ W-Arity, W-Name, W-TypeArity: a prelude call with too few arguments under a guard
// An entry fact naming a missing argument is no term: the checker reported the arity instead of panicking (mutation fuzzer). The guarded statement performs an op of an unbound name `n`.
//~ ERROR W-Name @11
//~ ERROR W-Arity @12
//~ ERROR W-TypeArity @12
//~ ERROR W-Name @13
//~ ERROR W-Name @15
use std::buf::{Buf::index_ref_checked as buf_ref_checked};
fn main() -> Unit {
    {
        n.spawn(|| -> Unit { t.throw("x") }) on_abort {
            let b = buf_ref_checked(1usize);
            destroy buf_ref_checked
        };
        destroy buf_ref_checked
    }
}
