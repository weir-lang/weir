// corpus.md §5.O.6 A-drop-glue-nested-same-struct-alloc ✅ accepted since `Alloc : Free` (decision 637): the nested `A`'s lexical `Free` is `main`'s `al`. Was R-DropRow

// `destroy[caps]` passes `caps` to the outermost struct's own drop only; the glue of a nested value of the same struct (`A` inside `Tracked[A]`) resolves lexically, and no `Free` is in scope. `check_destroy` used to remove the struct from the glue
// list, nested occurrence included, so that lexical `Free` was never checked (§8.14). Ambient monitor. `s.free` goes to the outer `A`'s drop only; the `A` stored in its tracked field is released with lexical capabilities, and no `Free` is in scope.
struct A: destruct { t: Tracked[A] } drop[f: Free] { () }
fn main[al: Alloc]() -> Unit {
    let s = arena[al]();
    let t: Tracked[A] = tracked_arena[al]();
    let inner: Tracked[A] = tracked_arena[al]();
    let x = alloc_ref(t, A { t: inner });
    let a = A { t: t };
    destroy[s.free] a
}
//| struct A: destruct { t: Tracked[A] } drop[f: Free] { () }
//| fn main() -> Unit {
//|     let s = arena();
//|     let t: Tracked[A] = tracked_arena();
//|     let inner: Tracked[A] = tracked_arena();
//|     let x = alloc_ref(t, A { t: inner });
//|     let a = A { t: t };
//|     destroy[s.free] a
//| }
