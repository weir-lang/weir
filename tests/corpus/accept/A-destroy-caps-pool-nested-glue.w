// corpus.md §5.K.50 A-destroy-caps-pool-nested-glue ✅ R-DropRow: `destroy[a] o` of a type with no drop of its own hands `a` to its fields' glue, not the innermost `Lg` in scope (value (), trace `a`)
// (kills `src/check/drops.rs:497:34: delete ! in Checker<'p>::check_destroy_value`) The innermost `Lg` is `fallible`, which glue cannot take (R-Bound); the supplied `a` is `tail` (decision 648).
//~ OUTCOME value ()
//~ TRACE a
effect Lg { fallible op log(m: Str) -> Unit; }
handler TailLg for Lg { tail log(m: Str) { event("a") } }
handler FailLg for Lg { fallible log(m: Str) { abort(()) } }
struct In: destruct { n: Int } drop[lg: Lg] { lg.log("in") }
struct Out: destruct { i: In }
fn main() -> Unit {
    with a = TailLg {
        let o = Out { i: In { n: 1 } };
        with b = FailLg { destroy[a] o }
    }
}
