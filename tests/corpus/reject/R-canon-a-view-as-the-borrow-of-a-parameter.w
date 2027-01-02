// corpus.md §5.W.17 R-canon-a-view-as-the-borrow-of-a-parameter ❌ R-Canon: `canon<T> Size<&T>` serves no `&Slice u8`, nor a bound's `It<&A>` an item that is a view

// Resolution binds `T` and `A` where no code writes them, so W-Type never saw `Slice u8` there, and `size_of<T>()` of an unsized type was 8 interpreted and no program native (decision 17705).
// --- shared setup ---
effect Size<Self_> { tail op size(__self: &Self_) -> usize; }
effect It<Self_, A> { tail op it(__self: &Self_) -> Int; }
struct S: forget copy { x: Int }
struct W<I>: forget copy { i: I }
handler SizeRef<T> for Size<&T> { tail size(__self: &&T) { size_of<T>() } }
canon<T> Size<&T> = SizeRef<T>;
handler ItS for It<S, &Slice u8> { tail it(__self: &S) { __self.x } }
canon It<S, &Slice u8> = ItS;
handler SizeW<I: canon(It<&A>), A> for Size<W<I>> { tail size(__self: &W<I>) { size_of<A>() } }
canon<I: canon(It<&A>), A> Size<W<I>> = SizeW<I, A>;
// --- case ---
//~ ERROR R-Canon @21
//~ ERROR R-Canon @23
//~ UNCHECKED ill-formed
fn main() -> usize {
    let b = b"ab";
    with h = canon Size<&Slice u8> { h.size(&b) };
    let w = W<S> { i: S { x: 1 } };
    with h = canon Size<W<S>> { h.size(&w) }
}
