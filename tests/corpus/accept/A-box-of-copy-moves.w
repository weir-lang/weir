// corpus.md §5.L.16 A-box-of-copy-moves ✅ W-Move

// `Box[r] C` is not bitcopy even when `C` is: `let c = b` moves the box, so `b` is no longer owned at scope exit (value 0).
//~ OUTCOME value 0
struct C: forget copy { v: Int }
fn main[alloc: Alloc, fr: Free]() -> Int {
    let b = new[alloc] C { v: 1 };
    let c = b;
    destroy c;
    0
}
//| let b = new[alloc] C { v: 1 }; let c = b; destroy c; 0   // C: forget copy
