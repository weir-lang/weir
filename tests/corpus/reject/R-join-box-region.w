// corpus.md §5.K.14 R-join-box-region ❌ W-Type

// Boxes in different regions have no join; typed as a box in `a`, the box in `b` would outlive its arena (region-liveness monitor). (kills `src/check/mod.rs:150:47: replace match guard r == q with true in bound_ty`)
//~ ERROR W-Type @13
//~ UNCHECKED violation region-liveness
struct S: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = with a { new[a.alloc] S { x: 1 } };
    let q = {
        let b = arena[al]();
        let n = with b { new[b.alloc] S { x: 2 } };
        if coin() { destroy n; p } else { destroy p; n }
    };
    let v = q.x;
    destroy q;
    v
}
//| let q = { let b = arena(); let n = with b { new[b.alloc] S { x: 2 } }; if coin() { destroy n; p } else { destroy p; n } };
