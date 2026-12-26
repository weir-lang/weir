// corpus.md §5.K.207 R-on-abort-cleanup-aborts-inside-a-guard ❌ R-OnAbort: a guard throws past a guard of its own, inside what another guard protects, which divides by what it knows
// Found by selfhost/fuzz (7257398): the self-hosted check handed the outer guard what the inner knew of its own locals, and halted.
//~ ERROR R-OnAbort @7
//~ UNCHECKED outcome
fn main() -> Unit { let k = 1u32; with c = Catch {
    {
        { () } on_abort { { c.throw("x") } on_abort { let z = 1; }; };
        c.throw("y")
    } on_abort { let z = div_proved(10u32, k); }
} }
handler Catch for Throw { raise throw(m: Str) { () } }
