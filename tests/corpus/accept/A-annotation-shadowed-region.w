// corpus.md §5.K.6 A-annotation-shadowed-region ✅ R-Home

// A written `Ref[p]` inside a block that shadows owner `p` names the inner `p`. A written region name denotes the binder in scope where it is written: the inner `p`.
//~ OUTCOME value 1
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let p = arena[al]();
    {
        let p = arena[al]();
        let r: Ref[p] P = alloc_ref(p, P { x: 1 });
        r.x
    }
}
//| let p = arena(); { let p = arena(); let r: Ref[p] P = alloc_ref(p, P { x: 1 }); r.x }
