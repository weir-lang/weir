// corpus.md §5.K.53 R-destroy-glue-reach-realtime ❌ R-Residual: `destroy` of a struct whose drop loops or calls an extern without a row puts `diverge` or `foreign` in a `realtime` row
// `destroy s` runs `s`'s glue in place: its divergence and foreign code are the destroy site's effect (`Reach::join` over the glue). (kills `replace Reach::join -> Reach with Default::default()` and `replace || with &&` on its `diverges` and `foreign`)
//~ ERROR R-Residual @8
//~ ERROR R-Residual @9
struct Spinny: destruct {} drop { loop { () } }
extern "C" fn ext() -> Unit { () }
struct Fo: destruct {} drop { ext() }
fn f() -> Unit within realtime { let s = Spinny {}; destroy s }
fn g() -> Unit within realtime { let s = Fo {}; destroy s }
fn main() -> Int { 0 }
