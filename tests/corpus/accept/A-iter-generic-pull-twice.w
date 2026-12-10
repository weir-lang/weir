// corpus.md §5.W.17 A-iter-generic-pull-twice ✅ R-HandOut clause 7, R-Loan: a generic function pulls twice through one `&mut I`, and its caller calls a single-pull generic function twice on the same iterator at `T = Int`: no item holds the `&mut` loan (decision 4094; decision 4069's repros, R-Loan before clause 7)
// Each `it.next(x)` result holds what `*x` holds, never `*x` (R-HandOut clause 7), so `second`'s first item ends no later pull, and `nth_or`'s result at `T = Int` borrows nothing of `x`. Pulls 1, 2, then 3 and 4: 100 + 20 + 4, value 124.
//~ OUTCOME value 124
// --- shared setup ---
effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T>; }
struct Count: destruct { n: Int, max: Int }
handler Iter__Count for Iter<Count, Int> {
    tail next(__self: &mut Count) {
        if __self.n < __self.max { __self.n = __self.n +% 1; Some<Int>(__self.n) } else { None<Int>() }
    }
}
canon Iter<Count, Int> = Iter__Count;
fn nth_or<I, T>[it: Iter<I, T> row {diverge}](x: &mut I, d: T) -> T {
    match it.next(x) { Some(v) => { destroy d; v }, None => d }
}
fn second<I, T>[it: Iter<I, T> row {diverge}](x: &mut I) -> Option<T> {
    let a = it.next(x);
    destroy a;
    it.next(x)
}
fn both<I>[it: Iter<I, Int> row {diverge}](x: &mut I) -> Int {
    let a = nth_or<I, Int>[it](x, 0);
    let b = nth_or<I, Int>[it](x, 0);
    let c = match second<I, Int>[it](x) { Some(v) => v, None => 0 };
    a *% 100 +% b *% 10 +% c
}
fn main() -> Int {
    let c = Count { n: 0, max: 9 };
    let r = with it = canon Iter<Count, Int> { both<Count>[it](&mut c) };
    destroy c;
    r
}
