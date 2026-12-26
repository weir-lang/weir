// corpus.md §5.K.208 A-loan-stored-by-a-closure-nobody-calls ✅ R-Loan: `f` would make `r` borrow `*b` and throw, and is never called: past the `with` `r` borrows `*s` alone, and `b` may be replaced
// Found by breaking the self-hosted check: with a mutant of `aborts` (origin.weir) it told otherwise, and no other case showed it.
//~ OUTCOME value 0
struct P: forget { x: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[a: Alloc]() -> Int {
    let b = new[a] P { x: 1 };
    let s = new[a] P { x: 0 };
    let r = &*s;
    with c = Catch {
        let f = |k: Bool| -> Unit { if k { let o = replace(&mut r, &*b); c.throw("x") } else {} };
    };
    let m = replace(&mut b, new[a] P { x: 2 });
    destroy m;
    let v = (*r).x;
    destroy b;
    destroy s;
    v
}
