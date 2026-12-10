// corpus.md §5.L.16 R-box-of-copy-use-after-move ❌ W-Move

// `let c = b` moves the box of bitcopy `C`; destroying `b` again would free it twice (object-liveness monitor).
//~ ERROR W-Move @11
//~ UNCHECKED violation object-liveness
struct C: forget copy { v: Int }
fn main[alloc: Alloc, fr: Free]() -> Int {
    let b = new[alloc] C { v: 1 };
    let c = b;
    destroy c;
    destroy b;
    0
}
//| let b = new[alloc] C { v: 1 }; let c = b; destroy c; destroy b; 0
