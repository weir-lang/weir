// corpus.md §5.K.9 A-guard-outside-with ✅ R-Edge
// `{ with p = Stop { p.park() }; 0 } on_abort { destroy g; }; destroy g`: the abort to `Stop` stays inside the guarded expression, so it does not run the guard. The guard is installed outside `Stop`'s `with`, so the abort to `Stop` does not cross it: `g` is still owned past the `with`.
//~ OUTCOME value 0
//~ TRACE drop
struct G: destruct { n: Int } drop { event("drop") }
effect Park { once op park() -> Unit; }
handler Stop for Park { once park() cont k { cancel k } }
fn main() -> Int {
    let g = G { n: 1 };
    let v = { with p = Stop { p.park() }; 0 } on_abort { destroy g; };
    destroy g;
    v
}
