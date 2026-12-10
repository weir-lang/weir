// corpus.md §5.K.196 A-mut-gate-canon-ambient-op-unbound ✅ R-Canon clause 8: `get<r, T: canon(Decode)>[al: Alloc[r]]` installs `canon Decode<T>[al]` serving `r`: `Decode`'s op names `_` beside `Self`, so no handler of it is region-bound and the installation at `T` binds no region (value 6)
// (kills `src/check/reflect.rs:347:13: replace && with || in Index<'p>::may_bind` and `346:9: replace Index<'p>::may_bind -> bool with true`, as of c44e5395, under which the trait admitted a region-bound handler and the installation was R-Canon)
//~ OUTCOME value 6
effect Decode<Self_> { fallible op decode(n: Int, b: &Box[_] Res) -> Self_ row { Alloc }; }
struct Res: forget { n: Int }
handler DecInt for Decode<Int> { fallible decode(n: Int, b: &Box[_] Res) { n +% b.n } }
canon Decode<Int> = DecInt;
fn get<r: region, T: canon(Decode)>[al: Alloc[r]](b: &Box[r] Res) -> T {
    with h = canon Decode<T>[al] { h.decode(5, b) }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let n = with a { let b = new[a.alloc] Res { n: 1 }; let m = get<Int>[a.alloc](&b); destroy[a.free] b; m };
    destroy a;
    n
}
