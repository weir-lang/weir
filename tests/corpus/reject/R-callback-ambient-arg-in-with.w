// corpus.md §5.D.1 R-callback-ambient-arg-in-with ❌ R-Home
// The parameter side of R-callback-ambient-result-in-with: `handle: fn(Box[_] Req)` takes a box in `serve`'s entry ambient region, so a `Box[frame] Req` allocated inside `with frame` is not one (R-Home at the call). Accepted before decision 377, the closure in `main` stored it in a tracked arena of `main`'s, outliving `frame` (region-liveness monitor).
//~ ERROR R-Home @9
//~ UNCHECKED violation region-identity
struct Req: destruct { n: Int }
struct Keep: destruct { b: Box[heap] Req }
fn serve[al: Alloc](handle: fn(Box[_] Req) -> Unit) -> Int {
    let frame = arena[al]();
    with frame { handle(new[frame.alloc] Req { n: 7 }) };
    destroy frame;
    0
}
fn main[al: Alloc, fr: Free]() -> Int {
    let t = tracked_arena[al]();
    let n = serve[al](|req: Box[_] Req| -> Unit { let k = alloc_ref(t, Keep { b: req }); () });
    destroy t;
    n
}
// Decision 12709: unchecked, region-identity reports the type naming a region its storage is not in before the run reaches what the header describes.
