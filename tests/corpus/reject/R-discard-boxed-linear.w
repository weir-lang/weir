// corpus.md §5.K.15 R-discard-boxed-linear ❌ R-Linear

// A boxed linear value is a box, so `discard` would skip its `free⟨a⟩`. `discard_abandons` must answer for `Box[a] L` itself, not only for `L`'s fields. (kills `src/check/index.rs:184:13: delete match arm Ty::Boxed(..)`)
//~ ERROR R-Linear @9
struct L: linear { v: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = with a { new[a.alloc] L { v: 1 } };
    discard b;
    1
}
//| let b = with a { new[a.alloc] L { v: 1 } }; discard b;
