// corpus.md §5.L.2 R-finally-guard-suspend-own ❌ R-Conform

// An `on_abort` guard in `finally[p]` runs on the guarded expression's abort paths, after the body's delimiter is popped: a suspension on the own capability there is the guarded expression's edge (R-Conform, as R-finally-suspend-own).
//~ ERROR R-Conform @6
effect Park { linear op park() -> Unit; }
handler Late for Park { linear park() cont k { resume k(()) } finally[p] { () on_abort { p.park() } } }
fn main() -> Unit { with p = Late { () } }
