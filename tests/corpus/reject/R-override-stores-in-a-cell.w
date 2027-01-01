// corpus.md §5.W.17 R-override-stores-in-a-cell ❌ R-Override: a type whose mutex holds a borrow may keep in it another argument's, through a shared borrow, which no interface says

// A generic caller hands `Same__keep` a borrow of its own local beside an `&T`: code that knows nothing of `T` keeps nothing behind one, and neither does an op of `Same`. At `Cell` the function stores it in the mutex (clause 7). A cell behind a shared borrow is no part of an interface (R-Store clause 20), so clause 5 sees nothing, and `main` reads the caller's dead frame.
// --- shared setup ---
effect Same<Self_> { tail op same(__self: &Self_, o: &Self_) -> Bool row {}; }
// --- case ---
//~ ERROR R-Override @12
//~ UNCHECKED violation borrow-liveness
struct Cell: destruct { m: Mutex[&Int] }
handler Same__Cell for Same<Cell> shared { tail same(__self: &Cell, o: &Cell) { true } }
fn Same__keep<Self_>[Same: Same<Self_> row {diverge}, l: Lock](s: &Self_, n: &Int) -> Unit { let _ = Same.same(s, s); let k = mutex(1); l.with_lock(&k, |p: &mut Int| -> Unit { *p = 2 }) }
fn Same__Cell__keep[Same: Same<Cell> row {diverge}, l: Lock](s: &Cell, n: &Int) -> Unit { l.with_lock(&s.m, |p: &mut &Int| -> Unit { *p = n }) }
canon Same<Cell> = Same__Cell { Same__keep = Same__Cell__keep };
fn wide<T>[Same: Same<T> row {diverge}, l: Lock](s: &T) -> Unit { let two = 2; Same__keep<T>[Same, l](s, &two) }
fn main[l: Lock]() -> Int {
    let one = 1;
    let c = Cell { m: mutex(&one) };
    { with h = canon Same<Cell> { wide<Cell>[h, l](&c) }; };
    let v = l.with_lock(&c.m, |p: &mut &Int| -> Int { **p });
    destroy c;
    v
}
