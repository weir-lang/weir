// corpus.md §5.K.208 R-owner-arena-made-from-a-destroyed-one ❌ R-Owner: `arena[a.alloc]` after `destroy a`
// Found by breaking the self-hosted check: with a mutant of `lost` (escape.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Owner @8
//~ UNCHECKED violation object-liveness
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    destroy a;
 let b = arena[a.alloc](); 0}
