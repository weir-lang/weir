// corpus.md §5.K.168 R-canon-row-cap-args ❌ R-Canon: a canonical handler takes its row's `Get` at `Get<Bool>`, but an installation supplies the row's effects at their defaults, so `b.get()`, typed `Bool`, would run the installation's `Get<Int>`
// Decision 3948. R-Canon clause 2 held a canonical handler's row capabilities within the trait row by effect name only, and the run time took them from the installation's `c̄` by name: the clause's `Bool` was the `Int` 5 (`main` ended `value 5`). A row capability is now at its effect's defaults, the instance an installation supplies (R-Canon at the `canon`). Unchecked, the run finds no `Get<Bool>` in `c̄`.
//~ ERROR R-Canon @9
//~ UNCHECKED ill-formed
effect Get<T = Int> { tail op get() -> T; }
effect Show<Self_> { tail op show(x: &Self_) -> Bool row { Get }; }
struct K: forget copy { k: Int }
handler ShowK[b: Get<Bool>] for Show<K> { tail show(x: &K) { b.get() } }
canon Show<K> = ShowK;
handler GI(v: Int) for Get { tail get() { self.v } }
fn main() -> Bool {
    let k = K { k: 1 };
    with gi = GI(5) {
        with h = canon Show<K>[gi] { h.show(&k) }
    }
}
