// corpus.md §5.K.208 R-home-argument-of-another-region-than-the-closures ❌ R-Home: the call gives `f` a `Ref[b]` where `u` fixes its region to `a`; the closure before it holds nothing across a wait
// Found by breaking the self-hosted check: with a mutant of `Judge::owns` (migrate.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Home @14
//~ UNCHECKED violation region-identity
struct P: forget { x: Int }
effect Use<T: forget> { once op use_it(v: T) -> Unit; }
handler Deref<r: region>(anchor: Ref[r] P) for Use<Ref[r] P> { tail use_it(v: Ref[r] P) { () } }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = arena[al]();
    let p = alloc_ref(a, P { x: 7 });
    let o = alloc_ref(b, 0);
    let f = for<r: region>[u: Use<Ref[r] P>] |y: Ref[r] P| -> Int { u.use_it(y); 0 };
    with u = Deref(p) { f[u](o) }
}
