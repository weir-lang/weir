// corpus.md §5.K.15 R-discard-linear-leaked-field ❌ R-Kinds, R-Linear, R-Escape, W-Move

// A `D` already leaked with its forgotten box, moved out through a borrow into a linear `L` and then `discard`ed, is not abandoned a second time: `abandoned` skips leaked objects. Unchecked, the run reaches the unconsumed `m`: linear monitor. (kills `src/interp.rs:2120:34: replace || with &&`)
//~ ERROR R-Kinds @11
//~ ERROR R-Linear @18
//~ ERROR R-Escape @19
//~ ERROR W-Move @19
//~ ERROR R-Linear @20
//~ UNCHECKED violation linear
struct D: destruct { v: Int } drop { () }
struct S: forget { d: D }
struct L: linear { d: D }
struct M: linear { v: Int }
fn main[alloc: Alloc]() -> Int {
    let b = new[alloc] S { d: D { v: 1 } };
    let r = &mut b.d;
    forget b;
    let m = M { v: 1 };
    let l = L { d: *r };
    discard l;
    1
}
//| forget b; let m = M { v: 1 }; let l = L { d: *r }; discard l;
