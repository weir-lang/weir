// corpus.md §5.W.17 R-override-bounds-more ❌ R-Override: a function that runs for another asks `copy` of a parameter that the declaration serves at any type

// The declaration serves `Pair<A>` at every `A`, so a call of `Id__twin` at a pair of boxes runs `Id__Pair__twin` (clause 3), which copies a box out of `a` and leaves its own `b` undestroyed.
// --- shared setup ---
effect Id<Self_: destruct> { tail op id(__self: &Self_) -> Int row {}; }
fn Id__twin<Self_: destruct canon(Id)>(_a: &Self_, b: Self_) -> Self_ { b }
struct Pair<A: destruct>: destruct { a: A, n: Int }
handler Id__Pair<A: destruct> for Id<Pair<A>> shared { tail id(__self: &Pair<A>) { __self.n } }
// --- case ---
//~ ERROR R-Override @12
//~ UNCHECKED violation explicit-drop
fn Id__Pair__twin<A: copy>(_a: &Pair<A>, b: Pair<A>) -> Pair<A> { Pair<A> { a: _a.a, n: b.n } }
canon<A: destruct> Id<Pair<A>> = Id__Pair<A> { Id__twin = Id__Pair__twin };
fn main[al: Alloc]() -> Int {
    let p = Pair<Box[_] Int> { a: new[al] (1), n: 2 };
    let q = Id__twin<Pair<Box[_] Int>>(&p, Pair<Box[_] Int> { a: new[al] (3), n: 4 });
    destroy p;
    let n = *q.a;
    destroy q;
    n
}
