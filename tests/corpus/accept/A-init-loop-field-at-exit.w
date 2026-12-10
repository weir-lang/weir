// corpus.md §5.K.63 A-init-loop-field-at-exit ✅ R-Init: a loop sets `p.a` only on the path that breaks out of it, so its back edge leaves `p` as the entry does
// Neighbour of R-init-loop-field-overwrite: the head and the back edge agree on `p` (decision 729), and the break path carries `p.a` out, where `p.b` completes it.
//~ OUTCOME value 0
//~ TRACE drop, drop
struct B: destruct { x: Int } drop[] { event("drop") }
struct P: destruct { a: B, b: B }
fn main() -> Int {
    let p: P = uninit;
    let i = 0;
    loop {
        if i == 2 { p.a = B { x: i }; break } else { () };
        i = i +% 1
    };
    p.b = B { x: 9 };
    destroy p;
    0
}
