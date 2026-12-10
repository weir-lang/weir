// corpus.md §5.W.17 A-canon-nested-stateless-callee ✅ R-Canon clause 2: a generic canonical handler hands its nested `Eq` capability to a `pub fn` that uses it while holding borrows of its arguments: `Eq`'s row is empty, so the capability is `shared` (decision 4450)
// `has`'s summary uses `e` while it holds `*xs` and `*k`, which in `LookTwo` are the perform's arguments: a use of an exclusive `e` could enter the state they borrow, so the clause's inferred bound needs `e: shared`. A stateless trait's canonical handlers have no state and are `shared`, as is its bound, so the nested capability meets it (formerly R-Canon, "needs `e: shared` of what an installation supplies"). Value 1.
//~ OUTCOME value 1
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool row {}; }
effect Look<Self_, K> { tail op find(__self: &Self_, k: &K) -> Bool row {}; }
struct Two<K>: destruct { a: K, b: K }
pub fn has<K>[e: Eq<K>](xs: &Two<K>, k: &K) -> Bool { e.eq(&xs.a, k) }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
handler LookTwo<K>[e: Eq<K>] for Look<Two<K>, K> { tail find(__self: &Two<K>, k: &K) { has<K>[e](__self, k) } }
canon<K: canon(Eq)> Look<Two<K>, K> = LookTwo<K>;
fn main() -> Int {
    let t = Two<Int> { a: 1, b: 2 };
    let k = 1;
    if with h = canon Look<Two<Int>, Int> { h.find(&t, &k) } { 1 } else { 0 }
}
