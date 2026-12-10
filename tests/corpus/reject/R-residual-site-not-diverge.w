// corpus.md §5.K.14 R-residual-site-not-diverge ❌ R-Residual

// An excluded atom is reported where it arises, even when the body also diverges (which the alias admits) on an earlier line. (kills `src/check/eff.rs:248:28: replace && with || in Eff::site_of`)
//~ ERROR R-Residual @10
//~ UNCHECKED violation effect-row
limit mayspin = names only {Signal} ground {diverge};
extern "C" fn log() -> Unit with { Stderr } { () }
fn f(n: Int) -> Unit within mayspin {
    if n > 0 { loop {} } else { () };
    log()
}
fn main() -> Unit { f(0) }
//| limit mayspin = names only {Signal} ground {diverge};
//| extern "C" fn log() -> Unit with { Stderr } { () }
//| fn f(n: Int) -> Unit within mayspin {
//|     if n > 0 { loop {} } else { () };
//|     log()
//| }
//| fn main() -> Unit { f(0) }
