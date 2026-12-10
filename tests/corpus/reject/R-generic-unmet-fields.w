// corpus.md §5.V R-generic-unmet-fields ❌ R-Linear
// Interpreter `unmet` on generic structs: leaving `Wrap<Tok>` holding a `linear` object unconsumed at scope exit fires `linear`, whereas `Wrap<Arena>` holding an `Arena` owner, a `CopyWrap<Tracked>` moved (a `copy` generic struct is bitcopy only where its argument is, R-Kinds clause 5, decision 4489) and taken apart to destroy its `Tracked` owner, and a copied `CopyWrap<Int>` are inert.
//~ ERROR R-Linear @16
//~ UNCHECKED violation linear
struct Tok: linear { x: Int }
struct Wrap<T: linear>: forget { v: T }
struct CopyWrap<T: linear>: forget copy { v: T }
effect Park { once op park() -> Unit; }
handler H[alloc: Alloc] for Park {
    once park() cont k {
        let wi1 = CopyWrap<Int> { v: 3 };
        let wi2 = wi1;
        let wt1 = CopyWrap<Tracked> { v: tracked_arena[alloc]() };
        let wt2 = wt1;
        match wt2 { CopyWrap(t1) => { destroy t1 } };
        let wg = Wrap<Tok> { v: Tok { x: wi1.v +% wi2.v } };
        let wc1 = CopyWrap<Cont[Unit, once]> { v: k };
        match wc1 { CopyWrap(k1) => { cancel k1 } };
        let a = arena[alloc]();
        let wa = Wrap<Arena> { v: a };
        ()
    }
}
fn main[alloc: Alloc]() -> Unit { with p = H[alloc] { p.park() } }
