// corpus.md §5.K.63 R-init-loop-refill-after-destroy ❌ R-Init
// R-init-loop-field-overwrite with `p` filled and destroyed in each iteration: the back edge leaves `p` moved out, not uninitialised, and the next iteration's field write lands in a moved-out place (object-liveness monitor). Only `let … = uninit` storage takes field writes before it is whole (R-Init), so the head's `p` and the back edge's differ (decision 729).
//~ ERROR R-Init @10
//~ UNCHECKED violation object-liveness
struct B: destruct { x: Int } drop[] { event("drop") }
struct P: destruct { a: B, b: B }
fn main() -> Int {
    let p: P = uninit;
    let i = 0;
    loop {
        p.a = B { x: i };
        p.b = B { x: i };
        destroy p;
        if i == 2 { break } else { () };
        i = i +% 1
    };
    0
}
