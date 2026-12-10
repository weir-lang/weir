// corpus.md §5.K.1 A-block-shadow-owner ✅ R-Escape Only a region owner declared in a block ends a region there; a local that shadows the owner's name does not


//~ OUTCOME value 3
struct Ast: forget { n: Int }
fn main[al: Alloc]() -> Int {
    let s = arena[al]();
    let v = with s { new[s.alloc] Ast { n: 3 } };
    let w = { let s = 0; v };
    let n = w.n;
    destroy w;
    n
}
//| let s = arena();
//| let v = with s { new[s.alloc] Ast { n: 3 } };
//| let w = { let s = 0; v };
