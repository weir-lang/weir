// corpus.md §5.K.33 A-op-origin-ignores-other-arg ✅ R-Escape: an op declaring `-> &{x} Int` returns no borrow of its other argument
// (kills `src/check/calls.rs:2389:13: delete match arm Ty::Borrow(_, _, Some(declared)) in Checker<'p>::check_perform`) `r` borrows `a` alone, so it outlives `b`'s block. Value 0 (the clause cancels).
//~ OUTCOME value 0
effect Pick { once op pick(x: &Int, y: &Int) -> &{x} Int; }
handler H for Pick { once pick(x: &Int, y: &Int) cont k { cancel k; 0 } }
fn main() -> Int {
    let a = 5;
    with h = H {
        let r = { let b = 2; h.pick(&a, &b) };
        *r
    }
}
