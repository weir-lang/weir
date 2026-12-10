// corpus.md §5.K.14 R-tracked-copy-released-inert ❌ R-Kinds, R-Linear, W-ExplicitDrop, W-Move

// Copies of a `copy` struct share its tracked owner; once one copy's is destroyed, leaving the other's released owner is not an explicit-drop violation; unchecked, the run reaches the unconsumed `l` (linear monitor). (kills `src/interp.rs:1570:47: replace match guard !self.regions[r].released with true in M<'a, 'p>::dropped`)
//~ ERROR R-Kinds @13
//~ ERROR W-ExplicitDrop @15
//~ ERROR W-ExplicitDrop @16
//~ ERROR R-Linear @17
//~ ERROR W-Move @18
//~ ERROR W-ExplicitDrop @20
//~ ERROR W-Move @20
//~ UNCHECKED violation linear
struct L: linear { v: Int }
struct T: forget copy { t: Tracked }
fn main[al: Alloc]() -> Unit {
    let a = T { t: tracked_arena[al]() };
    let b = a;
    let l = L { v: 1 };
    let t1 = a.t;
    destroy t1;
    let t2 = b.t;
    forget a;
    forget b;
    ()
}
//| struct T: forget copy { t: Tracked }
//| let a = T { t: tracked_arena() };
//| let b = a;
//| let l = L { v: 1 };
//| let t1 = a.t; destroy t1;
//| let t2 = b.t;
//| forget a; forget b;
