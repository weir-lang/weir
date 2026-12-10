// corpus.md §5.K.4 A-alias-diverge ✅ R-Residual An alias may admit `diverge`; a looping function then fits it (R-Residual)


//~ OUTCOME value 3
limit mayspin = names only {Signal} ground {diverge};
fn wait_for(n: Int) -> Int within mayspin { if n > 0 { n } else { loop {} } }
fn main() -> Int { wait_for(3) }
//| limit mayspin = names only {Signal} ground {diverge};
//| fn wait_for(n: Int) -> Int within mayspin { if n > 0 { n } else { loop {} } }
//| fn main() -> Int { wait_for(3) }
