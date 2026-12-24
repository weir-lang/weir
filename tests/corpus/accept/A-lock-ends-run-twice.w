// corpus.md §5.V A-lock-ends-run-twice ✅: a callback that borrows from the payload into a local of its own runs twice, in a closure called twice and bound to a name locked twice (decision 16240)
// The second run takes the loan again under the id of its first, which the first run's local, ended since, still names: it is no holder the lock's end would leave with a borrow (W-ClosureBorrow clause 9). Found by KeepsAdversary's round9 (`clo2`, `name2`).
//~ OUTCOME value 6
// --- shared setup ---
struct K: forget { x: Int }
fn main[lk: Lock]() -> Int {
    let a = K { x: 1 };
    let b = K { x: 2 };
    let t = mutex<&mut K>(&mut a);
    let u = mutex<K>(b);
    let acc = 0;
    let c = || -> Unit { lk.with_lock(&t, |y: &mut &mut K| -> Unit { let v = &(**y).x; acc = acc +% *v; }); };
    c();
    c();
    let d = |y: &mut K| -> Unit { let v = &(*y).x; acc = acc +% *v; };
    lk.with_lock(&u, d);
    lk.with_lock(&u, d);
    acc
}
