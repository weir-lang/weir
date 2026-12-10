// corpus.md §5.K.1 R-let-region-erase ❌ W-Type Annotating a local with another region does not erase the arena it lives in

// Without the check, R-Escape misses the box, and it is read after `s` is released.
//~ ERROR W-Type @8
//~ UNCHECKED violation region-identity
struct Ast: forget { n: Int }
fn main[al: Alloc]() -> Int {
    let b = { let s = arena[al](); let a: Box[_] Ast = with s { new[s.alloc] Ast { n: 1 } }; a };
    let n = b.n;
    destroy b;
    n
}
//| let b = { let s = arena(); let a: Box[_] Ast = with s { new[s.alloc] Ast { n: 1 } }; a };
// Decision 12709: unchecked, region-identity reports the type naming a region its storage is not in before the run reaches what the header describes.
