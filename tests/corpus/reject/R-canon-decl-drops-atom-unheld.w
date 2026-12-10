// corpus.md §5.W.17 R-canon-decl-drops-atom-unheld ❌ R-DropRow: A-canon-decl-drops-alloc's declaration bounded `drops {Lg}`: the handler's pool holds only the `Free` of the installation's `Alloc`, which holds an `Alloc` atom and not an `Lg` one (decision 10105)
// A declaration's atom is held by a pool capability of its effect, or by a `Free` only where the atom is an `Alloc` (R-Canon clause 12). Kills `src/check/mod.rs: replace && with || in Checker<'p>::destroyable_by`, which let any `Free` hold any atom. Static only.
//~ ERROR R-DropRow @11
effect Lg { tail op lg(n: Int) -> Unit; }
effect Keep<Self_> { fallible op keep(x: Self_, y: Self_) -> Self_ row {Alloc}; }
struct Hold<T>: destruct { v: T }
struct P: forget { x: Int }
handler KeepFirst<T: drops {al}>[al: Alloc] for Keep<Hold<T>> {
    fallible keep(x: Hold<T>, y: Hold<T>) { destroy y; x }
}
canon<T: drops {Lg}> Keep<Hold<T>> = KeepFirst<T>;
fn main[al: Alloc]() -> Int {
    let a = Hold<Box[_] P> { v: new[al] P { x: 1 } };
    let b = Hold<Box[_] P> { v: new[al] P { x: 2 } };
    let k = with h = canon Keep<Hold<Box[_] P>>[al] { h.keep(a, b) };
    let x = (*k.v).x;
    destroy k;
    x
}
