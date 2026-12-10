// corpus.md §5.K.196 R-mut-gate-canon-region-bound-written ❌ R-Canon: canonical handler `TagN`'s row capability written `Alloc[_]` serves its `_`, which its handled type `N[_]` names: it is region-bound as with `Alloc` unwritten, so `canon Tag<N[a]>` installed with `al`, serving the root, is refused (R-Canon clause 8)
// (kills `src/check/reflect.rs:354:84: replace == with != in Index<'p>::region_bound`, as of 84896eb4, under which a capability written `Alloc[_]` served no `_`, the handler was not region-bound and the installation was accepted)
//~ ERROR R-Canon @12
effect Tag<Self_> { tail op tag(__self: &Self_) -> Int row { Alloc }; }
struct P: forget { n: Int }
struct N: destruct { b: Box[home] P }
handler TagN[al: Alloc[_]] for Tag<N[_]> { tail tag(__self: &N[_]) { __self.b.n } }
canon Tag<N[_]> = TagN;
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let x = with a { N { b: new[a.alloc] P { n: 5 } } };
    let t = with h = canon Tag<N[a]>[al] { h.tag(&x) };
    destroy x;
    destroy a;
    t
}
