// corpus.md §5.K.33 A-destroy-caps-box-outer-drop ✅ R-DropRow: `destroy[caps]` of a `Box` hands `caps` to its pointee's own drop
// (kills `src/check/drops.rs:516:13: delete match arm Ty::Boxed(_, t) | Ty::Rc(_, t) | Ty::Mutex(t) in Checker<'p>::nested_glue_in`) `G`'s drop takes `s.free`, the only `Free` here: the box's own reclaim is the arena's (R-Owner), and the glue left to resolve lexically is all of it but `G`'s own drop, which is nothing. Value ().
//~ OUTCOME value ()
struct G: destruct { n: Int } drop[f: Free] { () }
fn main[al: Alloc]() -> Unit {
    let s = arena[al]();
    let b = with s { new[s.alloc] G { n: 1 } };
    destroy[s.free] b
}
