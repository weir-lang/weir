// corpus.md §5.P A-bound-row-wildcard ✅ A capability bound's row written as a wildcard in limit words: `row {names any ground {halt}}` (any effect, no ground atom but `halt`) and `row {names except {Stdout} ground {}}`, each supplied a handler whose clause row is within it

// The form R-Bound prints and declares for an inferred wildcard narrowing (decisions 5680, 5780): `relay` declares what `R-pub-rt-callback-alloc-diverge`'s fix writes, and `FixedBuffer`'s clause row `{Process}` is within it; `Tally`'s `{Signal}` is within `note`'s. Value 1, trace `signal:t`.
//~ OUTCOME value 1
//~ TRACE signal:t
use std::alloc::{FixedBuffer};
struct V: forget { x: Int }
effect Log { tail op log(x: Int) -> Unit; }
handler Tally[s: Signal] for Log { tail log(x: Int) { s.store("t") } }
fn render(acc: &mut Int, f: fn(Int) -> Int) -> Unit within realtime { *acc = f(*acc) }
pub fn relay[al: Alloc terminates row {names any ground {halt}}](acc: &mut Int) -> Unit {
    render(acc, |x: Int| -> Int { let b = new[al] V { x: x }; let r = b.x; forget b; r })
}
pub fn note[l: Log row {names except {Stdout} ground {}}](x: Int) -> Unit { l.log(x) }
fn main[p: Process, s: Signal]() -> Int {
    let a: Int = 1;
    let buf = array_repeat(0u8, 64);
    with fb = FixedBuffer[p](array_view_mut(&mut buf), 0usize) { relay[fb](&mut a) };
    with t = Tally[s] { note[t](a) };
    a
}
//| pub fn relay(acc: &mut Int) with al: Alloc terminates row {names any ground {halt}} { … }
//| pub fn note(x: Int) with Log row {names except {Stdout} ground {}} { log(x) }
