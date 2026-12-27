// corpus.md §5.K.207 R-ofact-abort-lands-after-write ❌ R-OverflowFact: an abort that is sure to come lands past the `with` that catches it, with what the body wrote
// The path past the `with` is the abort's, on which `d` is 0. (decision 16714).
//~ ERROR R-OverflowFact @9
//~ UNCHECKED violation fact
handler Catch for Throw { raise throw(m: Str) {} }
fn f() -> Int {
    let d = 1;
    with t = Catch { let g = || -> Unit { d = 0 }; with u = Catch { g(); t.throw("x") } };
    div_proved(10, d)
}
fn main() -> Int { f() }
