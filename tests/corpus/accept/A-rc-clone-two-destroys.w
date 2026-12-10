// corpus.md §5.K.14 A-rc-clone-two-destroys ✅ `rc_clone` then two destroys: the payload glue runs at the last destroy only
// `rc_clone` increments and performs nothing; the first `destroy` decrements, the second reaches zero and runs `P`'s glue, then frees the cell (decision 399). Value `()`, trace `p` once.
//~ OUTCOME value ()
//~ TRACE p
struct P: destruct { x: Int } drop { event("p") }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let c = with t { rc[t.alloc](P { x: 1 }) };
    let d = rc_clone(&c);
    destroy[] c;
    destroy[] d;
    destroy t
}
//| struct P: destruct { x: Int } drop { event("p") }
//| fn main() with Alloc {
//|     let t = tracked_arena();
//|     let c = with t { rc(P { x: 1 }) };
//|     let d = rc_clone(&c);
//| }
