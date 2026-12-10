// corpus.md §5.K.33 R-discard-mutex-box ❌ R-Linear: `discard l` abandons the box inside the `Mutex` in `l`'s field; unchecked, explicit-drop monitor
// (kills `src/interp/drop.rs:297:32: replace match guard !self.mutexes[m].destroyed with false in M<'a, 'p, 't>::abandoned`, `src/interp/drop.rs:297:32: delete ! in M<'a, 'p, 't>::abandoned`) `discard` walks a live `Mutex`'s contents as it walks fields: the `Box[heap] V` there is never destroyed.
//~ ERROR R-Linear @9
//~ UNCHECKED violation explicit-drop
struct V: forget { v: Int }
struct L: linear { m: Mutex[Box[heap] V] }
fn main[al: Alloc[heap]]() -> Int {
    let l = L { m: mutex(new[al] V { v: 1 }) };
    discard l;
    1
}
