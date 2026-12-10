// corpus.md §5.W.17 A-iter-generic-sum-by-value ✅ R-HandOut clause 7, R-Loan: a generic consumer owns its iterator and pulls it in a loop, adding each `T: copy` item into its accumulator through a trait capability: `next`'s result is unlent, so an item borrows what the iterator holds, never the iterator, and a `copy` item writes nothing it reaches (decision 4094)
// `sum` takes the iterator by value and pulls through `&mut j` again on every iteration: the item holds what `j` holds (here nothing), not `j`, so no loan of `j` outlives a pull (R-HandOut clause 7). `s = sm.plus(s, x)` hands two values that both reach what `i` brought, which Handing compares only beside a writer, and a `copy` value writes nothing (R-Loan clause 17). 1 + 2 + 3 + 4: value 10.
//~ OUTCOME value 10
// --- shared setup ---
effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T>; }
effect Sum<Self_> { tail op plus(__self: Self_, o: Self_) -> Self_; }
struct Count: destruct { n: Int, max: Int }
handler Iter__Count for Iter<Count, Int> {
    tail next(__self: &mut Count) {
        if __self.n < __self.max { __self.n = __self.n +% 1; Some<Int>(__self.n) } else { None<Int>() }
    }
}
canon Iter<Count, Int> = Iter__Count;
handler Sum__Int for Sum<Int> { tail plus(__self: Int, o: Int) { __self +% o } }
canon Sum<Int> = Sum__Int;
fn sum<I, T: copy>[it: Iter<I, T> row {diverge}, sm: Sum<T> row {diverge}](i: I, zero: T) -> T {
    let j = i;
    let s = zero;
    loop { match it.next(&mut j) { Some(x) => { s = sm.plus(s, x) }, None => { destroy j; return s } } }
}
fn main() -> Int {
    with it = canon Iter<Count, Int> { with sm = canon Sum<Int> {
        sum<Count, Int>[it, sm](Count { n: 0, max: 4 }, 0)
    } }
}
