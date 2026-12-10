// corpus.md §5.K.14 R-tracked-annot-unknown ❌ W-Name

// An unknown type inside a `Tracked[…]` release list is W-Name, and the binding is then an error value: no W-Type follows. (kills `src/check/mod.rs:268:13: delete match arm Ty::Owner(_, ts) in Checker<'p>::check_ty_wf`; `src/check/mod.rs:271:24: replace &= with |= in Checker<'p>::check_ty_wf`)
//~ ERROR W-Name @9
struct File: destruct { fd: Int } drop { event("close") }
fn main[al: Alloc]() -> Unit {
    let u = tracked_arena[al]();
    let x = alloc_ref(u, File { fd: 1 });
    let t: Tracked[Foo] = u;
    destroy t
}
//| struct File: destruct { fd: Int } drop { event("close") }
//| fn main() -> Unit {
//|     let u = tracked_arena();
//|     let x = alloc_ref(u, File { fd: 1 });
//|     let t: Tracked[Foo] = u;
//|     destroy t
//| }
