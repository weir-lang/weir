// corpus.md §5.S.2 R-closure-borrow-guard-stores-before-handing ❌ W-ClosureBorrow: a closure whose `on_abort` guard stores a borrow of the code around it is handed on, past the end of what it borrows
//~ ERROR W-ClosureBorrow @14
//~ UNCHECKED violation frozen-referent
// Nothing but the guard makes the borrow leave the closure, and the guard is on the way back from an abort of the call that the closure is handed to, so a checker that follows the code once meets the call before the store.
struct P: forget { x: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn zap(f: fn() -> Unit) -> Unit { f() }
fn main() -> Int {
    let b = P { x: 1 };
    let s = 0;
    let r = &s;
    with c = Catch {
        let f = || -> Unit { c.throw("x") on_abort { replace(&mut r, &b.x); } };
        zap(f)
    };
    b.x = 2;
    *r
}
