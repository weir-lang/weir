// corpus.md §5.K.8 R-guard-caught-raise ❌ W-ExplicitDrop, W-Move

// As R-guard-caught-cancel, caught by a `raise` clause (object-liveness monitor).
//~ ERROR W-ExplicitDrop @11
//~ ERROR W-Move @12
//~ UNCHECKED violation object-liveness
struct G: destruct { n: Int } drop { event("drop") }
handler Stop for Throw { raise throw(m: Str) { event("stop"); 0 } }
fn main() -> Int {
    let g = G { n: 1 };
    let v = with c = Stop { if true { c.throw("x") } else { () } on_abort { destroy g; }; 1 };
    destroy g;
    v
}
