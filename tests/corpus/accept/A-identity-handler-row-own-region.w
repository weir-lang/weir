// corpus.md §5.K.168 A-identity-handler-row-own-region ✅ R-canon-row-alloc-free-region installed by name: `with h = DecBox[a.alloc]` types `decode`'s result `Box[a] Res` through the handler's `_`, the region its `al` serves, and `region-identity` stays silent
// Decision 12708.
//~ OUTCOME value 5
effect Decode<Self_> { fallible op decode(n: Int) -> Self_ row { Alloc }; }
struct Res: forget { n: Int }
handler DecBox[al: Alloc] for Decode<Box[_] Res> { fallible decode(n: Int) { new[al] Res { n: n } } }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = with a { with h = DecBox[a.alloc] { h.decode(5) } };
    let n = p.n;
    destroy p;
    destroy a;
    n
}
