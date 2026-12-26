// corpus.md §5.J R-noreentry-shared-elsewhere ❌ R-NoReentry, R-Escape: a `once` clause runs its callback where its instance handles nothing, so a closure entering it is refused under a `shared` receiver too, directly and through a function (decision 16515)
//~ ERROR R-Escape @8
//~ ERROR R-NoReentry @11
//~ ERROR R-NoReentry @12
//~ UNCHECKED violation ambient
// --- shared setup ---
effect J { once op park(f: fn() -> Unit) -> Unit; raise op fail(m: Str) -> !; }
handler Sched for J shared { once park(f: fn() -> Unit) cont k { cancel k; f() } raise fail(m: Str) { event(m) } }
fn hand[c: J shared, d: J shared]() -> Unit { c.park(|| -> Unit { d.fail("two") }) }
fn main() -> Unit {
    with j = Sched { j.park(|| -> Unit { j.fail("one") }) };
    with j = Sched { hand[j, j]() }
}
