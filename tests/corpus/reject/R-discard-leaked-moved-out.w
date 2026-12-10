// corpus.md §5.K.14 R-discard-leaked-moved-out ❌ R-Kinds, R-Linear, R-Escape, W-Move, R-Forget

// The `D` moved out of a forgotten box through a borrow is already leaked, so `discard v` is not an explicit-drop violation; unchecked, the run reaches the unconsumed linear `l` (linear monitor). (kills `src/interp.rs:2055: replace || with && in discarded`, both operators)
//~ ERROR R-Kinds @12
//~ ERROR R-Linear @17
//~ ERROR R-Escape @18
//~ ERROR W-Move @18
//~ ERROR R-Forget @19
//~ UNCHECKED violation linear
struct L: linear { v: Int }
struct D: destruct { v: Int } drop { () }
struct S: forget { d: D }
fn main[alloc: Alloc]() -> Unit {
    let b = new[alloc] S { d: D { v: 1 } };
    let r = &mut b.d;
    forget b;
    let l = L { v: 1 };
    let v = *r;
    discard v;
    ()
}
//| let r = &mut b.d; forget b; let l = L { v: 1 }; let v = *r; discard v; ()
