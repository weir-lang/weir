// corpus.md §5.K.8 A-guard-caught-agree ✅ R-Edge

// `with p = Stop { p.park() on_abort { destroy g; }; destroy g }`: both paths out of the `with` destroy `g`.
//~ OUTCOME value 0
//~ TRACE drop
struct G: destruct { n: Int } drop { event("drop") }
effect Park { once op park() -> Unit; }
handler Stop for Park { once park() cont k { cancel k } }
fn main() -> Int {
    let g = G { n: 1 };
    with p = Stop { p.park() on_abort { destroy g; }; destroy g };
    0
}
