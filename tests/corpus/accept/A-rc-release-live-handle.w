// corpus.md §5.K.33 A-rc-release-live-handle ✅ during a tracked release, dropping the last handle of a cell whose glue has not run runs it there, before the release reaches the cell
// (kills `src/interp/drop.rs:517:57: replace && with || in M<'a, 'p, 't>::destroy_rc`, `src/interp/drop.rs:518:29: replace && with || in M<'a, 'p, 't>::destroy_rc`) The release goes in reverse: `W`'s glue drops `b`'s only handle, whose cell has not run its glue, so it runs now (`b`) before `X`'s (`x`); taking the release-time decrement for a live cell would defer `B`'s glue to the cell's own turn, after `x`. Value `()`, trace `w, b, x`.
//~ OUTCOME value ()
//~ TRACE w, b, x
struct B: destruct { x: Int } drop { event("b") }
struct X: destruct { x: Int } drop { event("x") }
struct W: destruct { b: Rc[home] B } drop { event("w") }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let b = with t { rc[t.alloc](B { x: 1 }) };
    let x = alloc_ref(t, X { x: 2 });
    let w = alloc_ref(t, W { b: b });
    destroy t
}
