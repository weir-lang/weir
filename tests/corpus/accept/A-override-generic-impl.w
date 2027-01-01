// corpus.md §5.W.17 A-override-generic-impl ✅ R-Override: a function that runs for another is generic in the declaration's parameters and in the regions of `Self`, and asks for the parameters' traits by `canon` bounds

// `Pair<A>`'s own `twice` installs `canon Same<A>` for its parameter. `Box[__s] A`'s has a region parameter for the region of `Self`, since a caller's box lies in any (clause 3): here an arena's. Value true.
// --- shared setup ---
effect Same<Self_> { tail op same(__self: &Self_, o: &Self_) -> Bool row {}; }
fn Same__twice<Self_>[Same: Same<Self_> row {diverge}](a: &Self_, b: &Self_) -> Bool { event("trait"); if Same.same(a, b) { Same.same(b, a) } else { false } }
handler Same__u8 for Same<u8> shared { tail same(__self: &u8, o: &u8) { *__self == *o } }
canon Same<u8> = Same__u8;
struct Pair<A>: forget { a: A, b: A }
handler Same__Pair<A: canon(Same)>[Same: Same<A> row {diverge}] for Same<Pair<A>> shared { tail same(__self: &Pair<A>, o: &Pair<A>) { if Same.same(&__self.a, &o.a) { Same.same(&__self.b, &o.b) } else { false } } }
fn Same__Pair__twice<A: canon(Same)>[Same: Same<Pair<A>> row {diverge}](a: &Pair<A>, b: &Pair<A>) -> Bool { event("pair"); with h = canon Same<A> { h.same(&a.a, &b.a) } }
canon<A: canon(Same)> Same<Pair<A>> = Same__Pair<A> { Same__twice = Same__Pair__twice };
handler Same__Box<s: region> for Same<Box[s] Int> shared { tail same(__self: &Box[s] Int, o: &Box[s] Int) { **__self == **o } }
fn Same__Box__twice<s: region>[Same: Same<Box[s] Int> row {diverge}](a: &Box[s] Int, b: &Box[s] Int) -> Bool { event("box"); **a == **b }
canon Same<Box[_] Int> = Same__Box { Same__twice = Same__Box__twice };
// --- case ---
//~ OUTCOME value true
//~ TRACE pair, box
fn wide<T>[Same: Same<T> row {diverge}](a: &T) -> Bool { Same__twice<T>[Same](a, a) }
fn main[al: Alloc]() -> Bool {
    let p = Pair<u8> { a: 1u8, b: 2u8 };
    let first = with h = canon Same<Pair<u8>> { wide<Pair<u8>>[h](&p) };
    let r = arena[al]();
    let second = with r {
        let b = new[r.alloc] (7);
        let same = with h = canon Same<Box[r] Int> { wide<Box[r] Int>[h](&b) };
        destroy b;
        same
    };
    if first { second } else { false }
}
