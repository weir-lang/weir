// corpus.md §5.V R-generic-unmet-cont-inert ❌ R-Kinds, W-ExplicitDrop, W-Move
// Copies of a `copy` struct `CopyK` share its continuation; once one copy's continuation is cancelled, leaving the other copy at scope exit does not fire `linear` in `unmet` (so the run reaches the undestroyed `wg: Wrap<G>` and fires `explicit-drop`). The copy is a concrete struct's: a generic `CopyWrap<Cont[Unit, once]>` is no longer `copy` (decision 4489), so it would move.
//~ ERROR R-Kinds @11
//~ ERROR W-ExplicitDrop @15
//~ ERROR W-ExplicitDrop @16
//~ ERROR W-ExplicitDrop @17
//~ ERROR W-Move @18
//~ UNCHECKED violation explicit-drop
struct G: destruct { x: Int } drop { event("drop") }
struct Wrap<T: linear>: forget { v: T }
struct CopyK: forget copy { v: Cont[Unit, once] }
effect Park { once op park() -> Unit; }
handler H for Park {
    once park() cont k {
        let wg = Wrap<G> { v: G { x: 1 } };
        let wc1 = CopyK { v: k };
        let wc2 = wc1;
        let k1 = wc1.v;
        cancel k1;
        ()
    }
}
fn main() -> Unit { with p = H { p.park() } }
