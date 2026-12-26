// corpus.md §5.K.207 A-guard-knows-past-a-guard-with-locals ✅ R-OverflowFact: an abort runs a guard that declares a local, then one that divides by what is known around both
// Found by selfhost/fuzz (7526839): the self-hosted check handed the outer guard facts of locals that it had taken back, and halted.
//~ OUTCOME value 5
fn main() -> Int { let k = 2; let n = 3; with c = Catch {
    {
        { c.throw("x") } on_abort { let z = 2; };
        c.throw("y")
    } on_abort { n = div_proved(10, k); }
}; n }
handler Catch for Throw { raise throw(m: Str) { () } }
