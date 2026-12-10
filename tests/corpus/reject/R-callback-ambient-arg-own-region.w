// corpus.md §5.D.1 R-callback-ambient-arg-own-region ❌ R-DropRow: R-callback-ambient-arg-in-with with the callback region-polymorphic: `handle` takes `Box[r] Req` for the `with frame` box, and the closure stores it, at `Keep<Box[r] Req>`, in `main`'s tracked arena, which outlives `frame`
// Decision 12871 (review of decision 12709). Every type names the region its storage lies in, so `region-identity` stays silent; the tracked arena's release would free a box in `r` with no `Free` serving it (R-DropRow), and unchecked the run destroys `frame` while that box is live (region-liveness monitor).
//~ ERROR R-DropRow @16
//~ UNCHECKED violation region-liveness
struct Req: destruct { n: Int }
struct Keep<B>: destruct { b: B }
fn serve[al: Alloc](handle: for<r: region> fn(Box[r] Req) -> Unit) -> Int {
    let frame = arena[al]();
    with frame { handle(new[frame.alloc] Req { n: 7 }) };
    destroy frame;
    0
}
fn main[al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    let n = serve[al](for<r: region> |req: Box[r] Req| -> Unit { let k = alloc_ref(t, Keep<Box[r] Req> { b: req }); () });
    destroy t;
    n
}
