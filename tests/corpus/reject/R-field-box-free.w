// corpus.md §5.K.3 R-field-box-free ❌ R-DropRow

// droprow(H[_]) includes free⟨_⟩ for its owned box field, and no `Free` is in `drop_it`'s Δ. (An `Alloc` serving the region would supply it: `Alloc : Free`, decision 637.)
//~ ERROR R-DropRow @8
//~ UNCHECKED violation ambient
struct P: forget { x: Int }
struct H: destruct { b: Box[home] P }
fn drop_it(h: H[_]) -> Unit { destroy h }
fn main[alloc: Alloc]() -> Unit { drop_it(H { b: new[alloc] P { x: 1 } }) }
//| struct H: destruct { b: Box[home] P }
//| let h = H { b: new[alloc] P { x: 1 } }; destroy h
