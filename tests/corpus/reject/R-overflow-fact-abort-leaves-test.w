// corpus.md §5.K.207 R-overflow-fact-abort-leaves-test ❌ R-OverflowFact: an abort to a `with` brings the facts where it is taken: the test that leads to `throw` holds there, not its opposite, so past the `with` nothing bounds `z - x`
// R-unwind-abort-path-own-facts assigns in the body; here only a test's two sides part.
//~ ERROR R-OverflowFact @8
//~ UNCHECKED violation fact
handler Catch for Throw { raise throw(m: Str) { () } }
fn f(x: u8, z: u8) -> u8 {
    with c = Catch { if x > z { c.throw("a") } else { () } };
    sub_proved(z, x)
}
fn main() -> u8 { f(30u8, 10u8) }
