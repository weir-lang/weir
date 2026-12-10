// corpus.md §5.U A-return-after-destroy ✅ W-ExplicitDrop
//~ OUTCOME value 7
//~ TRACE drop

// `destroy g` before `return 7` consumes `g` on the early-return path, and the other branch destroys `g` too.
struct G: destruct { n: Int } drop { event("drop") }
fn main() -> Int {
    let g = G { n: 7 };
    if true {
        let v = g.n;
        destroy g;
        return v
    } else {
        destroy g;
        0
    }
}
