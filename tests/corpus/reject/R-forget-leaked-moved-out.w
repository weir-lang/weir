// corpus.md §5.K.14 R-forget-leaked-moved-out ❌ R-Kinds, R-Linear, R-Escape, W-ExplicitDrop, W-Move

// `forget b` leaks the `D` inside the box; moved out through a borrow afterwards it stays leaked, and leaving it is not an explicit-drop violation; unchecked, the run reaches the unconsumed `l` (linear monitor). (kills `src/interp.rs:1536:34: replace || with && in M<'a, 'p>::dropped`)
//~ ERROR R-Kinds @12
//~ ERROR R-Linear @17
//~ ERROR R-Escape @18
//~ ERROR W-ExplicitDrop @18
//~ ERROR W-Move @18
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
    ()
}
//| let b = new[alloc] S { d: D { v: 1 } };
//| let r = &mut b.d;
//| forget b;
//| let l = L { v: 1 };
//| let v = *r;
