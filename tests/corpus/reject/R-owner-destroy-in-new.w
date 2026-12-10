// corpus.md §5.K.7 R-owner-destroy-in-new ❌ R-Owner

// A field initialiser of `new[a.alloc]` destroys `a`, and `new` checks `a.alloc` again once its fields are evaluated (decision 68; region-liveness monitor).
//~ ERROR R-Owner @9
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let n = with a { let b = new[a.alloc] P { x: { destroy a; 1 } }; let v = b.x; forget b; v };
    n
}
