// corpus.md §5.D R-drop-throw ❌ R-DropRow Core W reports R-Bound (decision 125)
// the glue is checked once, inference narrows the bound that would remove the error, and R-Bound is at the `destroy` (or `retire`) that supplies the capability.
//~ ERROR R-Bound @6
//~ UNCHECKED violation cleanup-escape
struct Flusher: destruct {} drop[t: Throw] { t.throw("io") }
fn main[t: Throw]() -> Unit { let x = Flusher {}; destroy x }
//| impl Drop for Flusher { fn drop(&own self) with Throw<IoError> { self.flush()? } }
