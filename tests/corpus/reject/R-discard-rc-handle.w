// corpus.md §5.K.33 R-discard-rc-handle ❌ R-Linear: `discard l` abandons the `Rc` handle in `l`'s field; unchecked, explicit-drop monitor
// (kills `src/interp/drop.rs:293:29: replace match guard !self.objs[o].destroyed() with false in M<'a, 'p, 't>::abandoned`, `src/interp/drop.rs:293:29: delete ! in M<'a, 'p, 't>::abandoned`) A live cell's handle is something `discard` abandons: the cell's count never reaches zero, so its glue never runs and it is never freed. The run then halts, so the end-of-run heap sweep, which would also report the cell, does not run.
//~ ERROR R-Linear @9
//~ UNCHECKED violation explicit-drop
struct V: forget { v: Int }
struct L: linear { r: Rc[heap] V }
fn main[al: Alloc[heap], f: Fatal]() -> Int {
    let l = L { r: rc[al](V { v: 1 }) };
    discard l;
    f.fatal("after")
}
