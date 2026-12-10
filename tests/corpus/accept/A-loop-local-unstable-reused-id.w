// corpus.md §5.K.41 A-loop-local-unstable-reused-id ✅ R-OverflowFact: a loop body's local borrowed mutably stops being unstable when the pass ends, so the next pass's local of the same id has facts
// `a` is declared in the loop body and borrowed `&mut`, which makes it unstable (no fact names it) for the rest of the pass. Body locals are rolled back with each pass and their ids reused, so leaving the body forgets `a` and its unstable mark; the next pass's `a = 5u8` again gives `a >= 1`, and `sub_proved(a, 1u8)` is proved on every pass. Value 3. (kills `src/check/facts.rs:1026:42: delete ! in Facts::retain_terms`: with no outer term unstable, the mark on `a`'s id would outlive the pass)
//~ OUTCOME value 3
fn main() -> u8 {
    let i = 0u8;
    loop {
        if i < 3u8 {
            let a = 5u8;
            let b = sub_proved(a, 1u8);
            let r = &mut a;
            *r = b;
            i = add_proved(i, 1u8);
        } else { break (); }
    };
    i
}
