// corpus.md §5.W.17 R-canon-nested-row-callee ❌ R-Canon clause 3: a nested trait capability of a trait with a row is exclusive, so a canonical clause handing it to a `pub fn` that uses it while holding the clause's arguments is outside the bound
// The twin of A-canon-nested-stateless-callee with `Note` in both rows: `EqInt`'s Δ_inst is the installation's `Note`, whose state the perform's arguments may borrow, so the bound's nested `Eq` is exclusive (decision 4450) and `LookTwo` needs `e: shared` of it.
//~ ERROR R-Canon @12
effect Note { tail op note() -> Unit; }
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool row { Note }; }
effect Look<Self_, K> { tail op find(__self: &Self_, k: &K) -> Bool row { Note }; }
struct Two<K>: destruct { a: K, b: K }
pub fn has<K>[e: Eq<K>](xs: &Two<K>, k: &K) -> Bool { e.eq(&xs.a, k) }
handler EqInt[n: Note] for Eq<Int> { tail eq(__self: &Int, o: &Int) { n.note(); *__self == *o } }
canon Eq<Int> = EqInt;
handler LookTwo<K>[n: Note, e: Eq<K>] for Look<Two<K>, K> { tail find(__self: &Two<K>, k: &K) { has<K>[e](__self, k) } }
canon<K: canon(Eq)> Look<Two<K>, K> = LookTwo<K>;
handler Quiet for Note { tail note() { () } }
fn main() -> Int {
    let t = Two<Int> { a: 1, b: 2 };
    let k = 1;
    with q = Quiet { if with h = canon Look<Two<Int>, Int>[q] { h.find(&t, &k) } { 1 } else { 0 } }
}
