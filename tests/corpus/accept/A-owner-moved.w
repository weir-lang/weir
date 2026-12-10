// corpus.md §5.K.5 A-owner-moved ✅ R-Owner

// Moving an owner keeps its region: `l` stays valid and `a2` allocates into it.
//~ OUTCOME value 3
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let l = alloc_ref(a, P { x: 1 });
    let a2 = a;
    let m = alloc_ref(a2, P { x: 2 });
    l.x +% m.x
}
//| let l = alloc_ref(a, P { x: 1 }); let a2 = a; let m = alloc_ref(a2, P { x: 2 }); l.x + m.x
