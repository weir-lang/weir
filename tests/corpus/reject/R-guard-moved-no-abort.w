// corpus.md §5.K.14 R-guard-moved-no-abort ❌ W-GuardMoved

// A guarded expression that consumes the guard's value is rejected even when it cannot abort after the move. (kills `src/check/drops.rs:482:33: delete ! in Checker<'p>::check_on_abort`)
//~ ERROR W-GuardMoved @9
struct Tok: linear {}
fn finish(t: Tok) -> Unit { discard t }
fn main() -> Int {
    let tok = Tok {};
    let n = { finish(tok); 1 } on_abort { finish(tok) };
    n
}
//| struct Tok: linear {}
//| fn finish(t: Tok) -> Unit { discard t }
//| fn main() -> Int {
//|     let tok = Tok {};
//|     let n = { finish(tok); 1 } on_abort { finish(tok) };
//|     n
//| }
