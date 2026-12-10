// corpus.md §5.K.5 R-owner-moved-box ❌ R-Escape

// `let a2 = a` moves the region to `a2`; destroying `a2` ends it while `b: Box[a] P` lives.
//~ ERROR R-Escape @13
//~ ERROR R-Escape @14
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = with a { new[a.alloc] P { x: 1 } };
    let a2 = a;
    destroy a2;
    let n = b.x;
    destroy b;
    n
}
//| let a2 = a; destroy a2; let n = b.x
