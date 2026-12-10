// corpus.md §5.S.2 A-loan-result-shared-of-mut-reborrowed-beside ✅ value 2: a call's shared result `w = peek(&mut m)` (`&Int`, refining the exclusive `&mut m`) is live while `s = &*m` is taken, then both are read
// A result of a type lending shared lends shared whatever it refines (`result_loan`'s `lends_shared`, decision 7354): nothing writes through `w`, so a shared reborrow of `*m` ends nothing `w` holds. A result loan made exclusive by its exclusive source, as an `&mut` result's is, was ended by `&*m` and refused this program (mutation survivor `loans.rs:773:43`, decision 7383). The unchecked run is quiet.
//~ OUTCOME value 2
fn peek(r: &mut &mut Int) -> &Int { &**r }
fn main() -> Int {
    let x = 1;
    let m = &mut x;
    let w = peek(&mut m);
    let s = &*m;
    *s +% *w
}
