// corpus.md §5.M.1 R-destroy-caps ❌ W-Name

// `destroy[caps]` resolves its capabilities by name; one no glue takes is unused (`destroy[t] h`; it was W-Arity while `caps` went positionally to the outermost `drop`, decision 2160).
//~ ERROR W-Name @7
//~ UNCHECKED ill-formed
struct G: destruct {} drop { event("drop:g") }
fn main[t: Signal]() -> Unit { let g = G {}; let h = G {}; destroy[zz] g; destroy[t] h }
