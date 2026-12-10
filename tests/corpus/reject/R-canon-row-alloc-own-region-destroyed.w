// corpus.md §5.K.168 R-canon-row-alloc-own-region-destroyed ❌ R-Escape: R-canon-row-alloc-region with the installation written `canon Decode<Box[a] Res>[a.alloc]`: the result is typed in the arena it lies in, and read after `destroy a`
// Decision 12871 (review of decision 12709). The canonical installation's written type names the arena its row `Alloc` serves, so R-Canon and `region-identity` stay silent; `p` depends on `a` (R-Escape at the read and at `destroy p`), and unchecked the run reads the box after its region is released (region-liveness monitor).
//~ ERROR R-Escape @14
//~ ERROR R-Escape @15
//~ UNCHECKED violation region-liveness
effect Decode<Self_> { fallible op decode(n: Int) -> Self_ row { Alloc }; }
struct Res: forget { n: Int }
handler DecBox[al: Alloc] for Decode<Box[_] Res> { fallible decode(n: Int) { new[al] Res { n: n } } }
canon Decode<Box[_] Res> = DecBox;
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = with a { with h = canon Decode<Box[a] Res>[a.alloc] { h.decode(5) } };
    destroy a;
    let n = p.n;
    destroy p;
    n
}
