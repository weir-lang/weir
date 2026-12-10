// corpus.md §5.M.1 R-perform-arity-owner-param ❌ W-Arity: a perform missing an argument whose parameter may hold an owner is W-Arity, and nothing is read for it

// Found by the mutation fuzzer (`WEIR_MUT_SEED=20261104`, mutant 1650944 of A-region-write-trait-param-copy-facts, `stmt-closure > splice-stmt > stmt-move`), where `weir check` panicked: `b.bump()` gives no argument for `__self: &T`, a parameter that may hold an owner, and the check that the backing such an argument brings enters no instance its clause holds (R-Loan clause 5, decision 2963) read the facts of argument 1, which a call with none given has not (decision 3260).
//~ ERROR W-Arity @11
//~ UNCHECKED ill-formed
effect Bump<Self_> { tail op bump(__self: &Self_) -> Unit; }
struct K: forget copy { k: Int }
handler Bump__K for Bump<K> { tail bump(__self: &K) { () } }
canon Bump<K> = Bump__K;
fn touch<T>[b: Bump<T>](a: &T) -> Unit {
    b.bump();
    b.bump(a)
}
fn main() -> Int {
    let k = K { k: 1 };
    with h = canon Bump<K> { touch<K>[h](&k) };
    0
}
