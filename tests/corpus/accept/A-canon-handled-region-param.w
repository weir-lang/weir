// corpus.md §5.K.168 A-canon-handled-region-param ✅ R-Canon: a canonical handler of a homed type takes the type's region as a parameter of its own, `TagN<s: region>[al: Alloc] for Tag<N[s]>`, so its row `Alloc` serves `_`, apart from it: the clause reads the instance and allocates its result where the installation's `Alloc` does (value 5)
// Decision 4375 (R-Canon §2.3 attempt, decision 4370; gap 4039 (b)). Resolution matches `Self` regions aside, and the clause holds at every region the parameter `s` takes; `new[al]` builds a `Box[_] P`, which the op declares. Written `for Tag<N[_]>`, the handler is R-Canon (clause 8): its `_` would be the instance's region and the one `al` serves at once.
//~ OUTCOME value 5
effect Tag<Self_> { fallible op tag(__self: &Self_) -> Box[_] P row { Alloc }; }
struct P: forget { n: Int }
struct N: destruct { b: Box[home] P }
handler TagN<s: region>[al: Alloc] for Tag<N[s]> { fallible tag(__self: &N[s]) { new[al] P { n: __self.b.n } } }
canon Tag<N[_]> = TagN;
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    let x = with a { N { b: new[a.alloc] P { n: 5 } } };
    let t = with h = canon Tag<N[a]>[al] { h.tag(&x) };
    destroy x;
    destroy a;
    let n = t.n;
    destroy[fr] t;
    n
}
