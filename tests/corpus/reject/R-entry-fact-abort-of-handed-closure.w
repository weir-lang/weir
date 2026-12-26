// corpus.md §5.W.3 R-entry-fact-abort-of-handed-closure ❌ R-EntryFact: a closure handed on aborts to the `with`, past which `x` is what it was at the abort
//~ ERROR R-EntryFact @11
//~ UNCHECKED violation fact
effect Ex { raise op boom() -> !; }
handler Catch for Ex { raise boom() { 7 } }
fn need(x: Int) -> Int requires x < 10 { x }
fn apu(f: fn() -> Unit) -> Unit { f() }
fn main() -> Int {
    let x = 3;
    with c = Catch { { x = 99; apu(|| -> Unit { if coin() { c.boom() } else { () } }); x = 3; } on_abort { () }; 0 };
    need(x)
}
