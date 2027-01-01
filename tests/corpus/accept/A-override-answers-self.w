// corpus.md §5.W.17 A-override-answers-self ✅ R-Override: a function answers its trait's `Self` at a type that holds a borrow in a value of the declaration's parameter alone

// `Same__pick` answers a `Self`, which its caller takes to hold what either argument holds (R-Store clause 19). `Slot<A>`'s takes the `A` out of the one and answers it in another `Slot`: a value it was handed (clause 7). `Int` holds no borrow, so of `Same__Int__pick` there is nothing to say. Value 14.
// --- shared setup ---
effect Same<Self_> { tail op same(__self: &Self_, o: &Self_) -> Bool row {}; }
// --- case ---
//~ OUTCOME value 14
struct Slot<A>: forget { r: A }
handler Same__Slot<A> for Same<Slot<A>> shared { tail same(__self: &Slot<A>, o: &Slot<A>) { true } }
fn Same__pick<Self_>[Same: Same<Self_> row {diverge}](s: Self_, n: &Self_) -> Self_ { let _ = Same.same(&s, n); s }
fn Same__Slot__pick<A: copy>[Same: Same<Slot<A>> row {diverge}](s: Slot<A>, n: &Slot<A>) -> Slot<A> { Slot<A> { r: n.r } }
canon<A: copy> Same<Slot<A>> = Same__Slot<A> { Same__pick = Same__Slot__pick };
handler Same__Int for Same<Int> shared { tail same(__self: &Int, o: &Int) { true } }
fn Same__Int__pick[Same: Same<Int> row {diverge}](s: Int, n: &Int) -> Int { *n }
canon Same<Int> = Same__Int { Same__pick = Same__Int__pick };
fn main() -> Int {
    let one = 1;
    let two = 5;
    let t = Slot<&Int> { r: &two };
    let r = with h = canon Same<Slot<&Int>> { Same__pick<Slot<&Int>>[h](Slot<&Int> { r: &one }, &t) };
    *r.r +% with h = canon Same<Int> { Same__pick<Int>[h](1, &9) }
}
