// corpus.md §5.K.63 R-init-loop-field-overwrite ❌ R-Init
// A loop head carries what the back edge initialised (decision 729): `p.a` is set at the back edge and unset at the loop's entry, so the next iteration writes it again over a live `B` (explicit-drop monitor). Before decision 729 a loop's head joined origins, owners, stale tokens and facts but not `uninit`, so every pass started from the entry's `p` and the overwrite went unseen.
//~ ERROR R-Init @10
//~ UNCHECKED violation explicit-drop
struct B: destruct { x: Int } drop[] { event("drop") }
struct P: destruct { a: B, b: B }
fn main() -> Int {
    let p: P = uninit;
    let i = 0;
    loop {
        p.a = B { x: i };
        if i == 2 { break } else { () };
        i = i +% 1
    };
    p.b = B { x: 9 };
    destroy p;
    0
}
