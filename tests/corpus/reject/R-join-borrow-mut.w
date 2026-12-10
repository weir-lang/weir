// corpus.md §5.K.14 R-join-borrow-mut ❌ W-Type

// A shared and a mutable borrow have no join, even of the same referent type. (kills `src/check/mod.rs:152:49: replace match guard m == n with true in bound_ty`)
//~ ERROR W-Type @6
fn pick(c: Bool, p: &Int, q: &mut Int) -> Int {
    let r = if c { p } else { q };
    *r
}
fn main() -> Int {
    let x = 1;
    let y = 2;
    pick(coin(), &x, &mut y)
}
//| fn pick(c: Bool, p: &Int, q: &mut Int) -> Int { let r = if c { p } else { q }; *r }
