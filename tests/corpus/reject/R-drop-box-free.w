// corpus.md §5.K.3 R-drop-box-free ❌ R-DropRow

// destroying `Box[_] P` needs free⟨_⟩, and a `Free` handler that serves no region does not supply it, in `drop_it`, which has no `Alloc`. (An `Alloc` serving the region would supply it: `Alloc : Free`, decision 637.)
//~ ERROR R-DropRow @8
//~ UNCHECKED violation ambient
struct P: forget { x: Int }
handler NoFree for Free { tail free(p: Mem[_]) { discard p } }
fn drop_it(b: Box[_] P) -> Unit { with f = NoFree { destroy b } }
fn main[alloc: Alloc]() -> Unit { drop_it(new[alloc] P { x: 1 }) }
//| handler NoFree for Free { tail free(p: Mem) { () } }
//| with f = NoFree { let b = new[alloc] P { x: 1 }; destroy b }
