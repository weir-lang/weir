// corpus.md §5.K.207 R-residual-block-runs-a-callback ❌ R-Residual: a `within` block runs a callback parameter that nothing holds to its limit: by calling it, by handing it to a function that does, and in a closure handed on
// The self-hosted check judged callbacks against the limits of functions and types alone.
//~ ERROR R-Residual @8
//~ ERROR R-Residual @9
//~ ERROR R-Residual @10
//~ UNCHECKED outcome
limit soft = names only {Alloc, Free} ground {heap, block, halt};
fn calls(f: fn() -> Unit) -> Unit { within soft { f() } }
fn hands(f: fn() -> Unit) -> Unit { within soft { k(f) } }
fn wraps(f: fn() -> Unit) -> Unit { within soft { k(|| -> Unit { f() }) } }
fn k(f: fn() -> Unit) -> Unit { f() }
fn main() -> Unit { calls(|| -> Unit { () }); hands(|| -> Unit { () }); wraps(|| -> Unit { () }); () }
