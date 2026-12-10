// corpus.md §5.K.196 A-mut-gate-canon-served-named-cap ✅ R-Canon clause 8: `get<r>[b: Alloc[r]]` installs `canon Decode<Box[r] Res>[b]`: the capability `b`, supplied by name, serves `r`, the region `DecBox`'s `_` binds to, so the installation resolves (decision 4451; value 5)
// (kills `src/check/reflect.rs:104:17: delete match arm Some(Binding::Cap(i)) in served`, as of c44e5395, under which a capability supplied by name served `_` and the installation was R-Canon)
//~ OUTCOME value 5
effect Decode<Self_> { fallible op decode(n: Int) -> Self_ row { Alloc }; }
struct Res: forget { n: Int }
handler DecBox[al: Alloc] for Decode<Box[_] Res> { fallible decode(n: Int) { new[al] Res { n: n } } }
canon Decode<Box[_] Res> = DecBox;
fn get<r: region>[b: Alloc[r]]() -> Box[r] Res {
    with h = canon Decode<Box[r] Res>[b] { h.decode(5) }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = with a { get[a.alloc]() };
    let n = p.n;
    destroy p;
    destroy a;
    n
}
