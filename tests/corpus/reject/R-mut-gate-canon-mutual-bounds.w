// corpus.md §5.K.196 R-mut-gate-canon-mutual-bounds ❌ R-Canon: `canon<T: canon(F<A>), A> E<T, A>` and `canon<T: canon(E<A>), A> F<T, A>` determine each other's `A` at the same `T`: resolving `E<Int, Int>` meets `F<Int, Int>` and then `E<Int, Int>` again, a chain resolution cuts at its depth bound and reports (R-Canon clause 5, decision 4065)
// (kills `src/check/reflect.rs:217:82: replace + with * in Index<'p>::determine`, as of c44e5395, under which the depth stayed 0 and resolution recursed until the checker's stack overflowed)
//~ ERROR R-Canon @12
effect E<Self_, T> { tail op e(__self: &Self_) -> Int; }
effect F<Self_, T> { tail op f(__self: &Self_) -> Int; }
handler HE<T, A> for E<T, A> { tail e(__self: &T) { 1 } }
handler HF<T, A> for F<T, A> { tail f(__self: &T) { 2 } }
canon<T: canon(F<A>), A> E<T, A> = HE<T, A>;
canon<T: canon(E<A>), A> F<T, A> = HF<T, A>;
fn main() -> Int {
    let x = 5;
    with h = canon E<Int, Int> { h.e(&x) }
}
