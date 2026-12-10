// corpus.md §5.K.2 R-queue-undestroyed ❌ R-Linear

// `Queue` is linear, so even an empty one must be consumed with `drop_empty` (linear monitor).
//~ ERROR R-Linear @6
//~ UNCHECKED violation linear
fn main() -> Unit { let q: Queue[Unit, once] = queue(); () }
//| fn main() -> Unit { let q: Queue[Unit, once] = queue(); () }
