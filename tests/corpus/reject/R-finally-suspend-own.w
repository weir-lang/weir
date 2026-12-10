// corpus.md §5.L.2 R-finally-suspend-own ❌ R-Conform

// `finally` runs after the body's delimiter is popped, so a suspension on the own capability has no delimiter (ambient monitor).
//~ ERROR R-Conform @7
//~ UNCHECKED violation ambient
effect Park { once op park() -> Unit; }
handler Late for Park { once park() cont k { resume k(()) } finally[p] { p.park() } }
fn main() -> Unit { with p = Late { () } }
//| handler Late for Park { once park() cont k { resume k(()) } finally { p.park() } }
//| with p = Late { () }
