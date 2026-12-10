// corpus.md §5.D.1 A-home-borrowed-owner-let-region ✅ R-Home: a local borrowing an owner names its brand's region, as a parameter borrowing one does (value 5)
// `let m = &mut a` has type `&mut Arena[a]`, so a written `Ref[m]` names `a`'s region (core.md R-Home clause 12). Before decision 695 W-Name admitted `m` while resolution left it spelled, so `Ref[m] Int` matched nothing (W-Type).
//~ OUTCOME value 5
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let m = &mut a;
    let r: Ref[m] Int = alloc_ref(*m, 5);
    *r
}
