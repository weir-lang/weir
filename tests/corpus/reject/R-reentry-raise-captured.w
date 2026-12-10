// corpus.md §5.K.2 R-reentry-raise-captured ❌ R-NoReentry, R-Escape

// The clause runs the callback after its delimiter was captured, so the abort to `j` finds no handler (ambient). The callback is a borrow of the perform site's frame, which `cancel k` unwound before the call (R-Escape, decision 71).
//~ ERROR R-Escape @12
//~ ERROR R-NoReentry @15
//~ UNCHECKED violation ambient
effect Job {
    once op park(f: fn() -> Unit) -> Unit;
    raise op fail(m: Str) -> !;
}
handler Sched for Job {
    once park(f: fn() -> Unit) cont k { cancel k; f() }
    raise fail(m: Str) { event(m) }
}
fn main() -> Unit { with j = Sched { j.park(|| -> Unit { j.fail("boom") }) } }
//| once park(f: fn() -> Unit) cont k { cancel k; f() }
//| with j = Sched { j.park(|| -> Unit { j.fail("boom") }) }
