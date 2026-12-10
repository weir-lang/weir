// corpus.md §5.K.14 A-rc-dag-release-order ✅ A tracked cell's payload holds an `Rc` to another tracked cell: destroying the outer cell's last handle runs its glue, which destroys the inner handle, so the inner glue runs last

// `b` is cloned into `a`'s payload, so `b` has two handles. `destroy b` leaves one (the one in `a`); `destroy a` reaches zero, runs `A`'s glue (trace `a`), which destroys the inner handle; that reaches zero and runs `B`'s glue (trace `b`) before the region releases. Value `()`, trace `a, b`.
//~ OUTCOME value ()
//~ TRACE a, b
struct B: destruct { x: Int } drop { event("b") }
struct A: destruct { b: Rc[home] B } drop { event("a") }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let b = with t { rc[t.alloc](B { x: 1 }) };
    let a = with t { rc[t.alloc](A { b: rc_clone(&b) }) };
    destroy[] b;
    destroy[] a;
    destroy t
}
//| struct B: destruct { x: Int } drop { event("b") }
//| struct A: destruct { b: Rc<B> in home } drop { event("a") }
//| fn main() with Alloc {
//|     let t = tracked_arena();
//|     let b = with t { rc(B { x: 1 }) };
//|     let a = with t { rc(A { b: rc_clone(&b) }) };
//| }
