// corpus.md §5.K.207 R-residual-block-runs-a-callback ❌ R-Residual: a `within` block runs a callback parameter that nothing holds to its limit: by calling it, by handing it to a function that does, in a closure handed on, and in the clause of a handler it installs
// The self-hosted check judged callbacks against the limits of functions and types alone.
//~ ERROR R-Residual @11
//~ ERROR R-Residual @12
//~ ERROR R-Residual @13
//~ ERROR R-Residual @14
//~ UNCHECKED outcome
limit soft = names only {Alloc, Free, Ru} ground {heap, block, halt};
effect Ru { tail op run(f: fn() -> Unit) -> Unit; }
handler RuH for Ru { tail run(f: fn() -> Unit) { f() } }
fn calls(f: fn() -> Unit) -> Unit { within soft { f() } }
fn hands(f: fn() -> Unit) -> Unit { within soft { k(f) } }
fn wraps(f: fn() -> Unit) -> Unit { within soft { k(|| -> Unit { f() }) } }
fn installs() -> Unit { within soft { with r = RuH { r.run(|| -> Unit { () }) } } }
fn k(f: fn() -> Unit) -> Unit { f() }
fn main() -> Unit { calls(|| -> Unit { () }); hands(|| -> Unit { () }); wraps(|| -> Unit { () }); installs(); () }
