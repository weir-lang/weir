// corpus.md §5.S.6 R-rc-holder-local-replaced ❌ R-Loan: `&*c` lends the local `c` holding the `Rc`, so `replace(&mut c, …)` ends it and `*s` after is R-Loan (the witness of decision 7771; decision 7820)
// `destroy o` drops the old handle's last copy and frees the cell `s` points into: a borrow past an `Rc` lends the place holding the handle, as one through a `Box` lends the box's (R-Loan clause 24 [from Rust: `&*rc` borrows `rc`]). Unchecked, object-liveness reports the read.
//~ ERROR R-Loan @10
//~ UNCHECKED violation object-liveness
fn main[al: Alloc]() -> Int {
    let c = rc[al](1);
    let s = &*c;
    let o = replace(&mut c, rc[al](7));
    destroy[al] o;
    let v = *s;
    destroy[al] c;
    v
}
//| let c = rc(1);
//| let s = &*c;
//| let o = replace(&mut c, rc(7));
//| destroy o;
//| *s
