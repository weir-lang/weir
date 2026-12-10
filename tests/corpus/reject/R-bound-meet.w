// corpus.md §5.J R-bound-meet ❌ R-Residual: `quiet = realtime + names except {Log}` excludes both what `realtime` does and the `Log` ops
// `+` meets limits (effect-bounds.md §4.2): `quiet` admits the ground atoms `realtime` admits and the ops `names except {Log}` admits. `f` declares a `Log` capability, which the met names exclude (reported at the parameter, the residual `Log` not again); `g` may diverge, which `realtime`'s ground excludes. Unchecked, `effect-row` fires at `f`'s `log`.
//~ ERROR R-Residual @9
//~ ERROR R-Residual @10
//~ UNCHECKED violation effect-row
effect Log { tail op log(s: Str) -> Unit; }
handler Quiet for Log { tail log(s: Str) { () } }
limit quiet = realtime + names except {Log};
fn f[l: Log]() -> Int within quiet { l.log("x"); 1 }
fn g(n: Int) -> Int within quiet { loop { if n > 0 { break } else { () } }; n }
fn main() -> Int { with l = Quiet { f[l]() +% g(1) } }
