// corpus.md §5.K.14 R-finally-own-site ❌ R-Conform

// A `finally` that aborts to its own capability is reported at the op, not at the `finally`. (kills `src/check/eff.rs:268:9: replace Eff::level_site -> Option<Span> with None`)
//~ ERROR R-Conform @11
//~ UNCHECKED violation ambient
effect Job { raise op fail(m: Str) -> !; }
handler Sched for Job {
    raise fail(m: Str) { event(m) }
    finally[j] {
        event("closing");
        j.fail("late")
    }
}
fn main() -> Unit { with j = Sched { () } }
//| effect Job { raise op fail(m: Str) -> !; }
//| handler Sched for Job {
//|     raise fail(m: Str) { event(m) }
//|     finally[j] {
//|         event("closing");
//|         j.fail("late")
//|     }
//| }
//| fn main() -> Unit { with j = Sched { () } }
