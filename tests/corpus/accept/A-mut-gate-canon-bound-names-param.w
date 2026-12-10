// corpus.md §5.K.196 A-mut-gate-canon-bound-names-param ✅ R-Canon: a function's bound `I: canon(Iter<T>)` names its other parameter `T`, which the call's type arguments instantiate: `first<Int, Count>` requires `canon Iter<Count, Int>` (R-Canon clause 5, decision 4060)
// (kills `src/check/mod.rs:1168:53: delete ! in Checker<'p>::type_args_in`, as of b3dd1345, under which the bound's `T` was not substituted and the call was R-Canon @17) `Count` from 4: value 5.
//~ OUTCOME value 5
effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T>; }
struct Count: destruct { n: Int, max: Int }
handler Iter__Count for Iter<Count, Int> {
    tail next(__self: &mut Count) {
        if __self.n < __self.max { __self.n = __self.n +% 1; Some<Int>(__self.n) } else { None<Int>() }
    }
}
canon Iter<Count, Int> = Iter__Count;
fn first<T, I: canon(Iter<T>)>(it: &mut I) -> Option<T> {
    with h = canon Iter<I, T> { h.next(it) }
}
fn main() -> Int {
    let c = Count { n: 4, max: 9 };
    match first<Int, Count>(&mut c) { Some(x) => x, None => 0 }
}
