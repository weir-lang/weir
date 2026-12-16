// corpus.md §5.K.42 R-forget-bytes-slice-stale ❌ R-Escape: a `slice` of `w.b` read after `forget w`; unchecked, the forgotten struct's bytes ended with it
// (kills `src/interp/drop.rs:319:13: delete match arm Value::Obj(o) in M<'a, 'p, 't>::give_up`, `src/interp/place.rs:180:9: replace Obj<'_>::mark_ended with ()`, `src/interp/place.rs:180:23: replace != with == in Obj<'_>::mark_ended`) Decision 569: `forget` gives the value up, its inline storage ends (`end_inline`) and stays a tombstone, so the view finds it ended (borrow-liveness). Without the arm nothing ends and the read succeeds; without the tombstone the freed bytes are read (a panic). `W` is not `copy`: `forget` of a byte array alone consumes a copy and ends nothing (decision 4865, A-bytes-copy).
//~ ERROR R-Escape @9
//~ UNCHECKED violation borrow-liveness
fn main[p: Panic]() -> Int {
    let w = W { b: array_repeat(0u8, 4) };
    let r = slice[p](array_view(&w.b), 0, 4);
    forget w;
    from<u8, Int>(byte_at[p](r, 0))
}
struct W: forget { b: Array[4] u8 }
