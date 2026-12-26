// corpus.md §5.K.208 R-move-each-destroy-past-a-join-that-lost-the-value ❌ W-Move, W-ExplicitDrop: `g` is gone on one of the paths that meet after the `with` (W-ExplicitDrop there), and each `destroy` after that is of a value that may be gone
// Found by breaking the self-hosted check: with a mutant of `empties` (flow.weir) it told otherwise, and no other case showed it.
//~ ERROR W-ExplicitDrop @11
//~ ERROR W-Move @12
//~ ERROR W-Move @13
//~ UNCHECKED violation object-liveness
struct G: destruct { n: Int } drop {}
handler Stop for Throw { raise throw(m: Str) { 0 } }
fn main() -> Int {
    let g = G { n: 1 };
    let v = with c = Stop { if true { c.throw("x") } else {} on_abort { destroy g; }; 0 };
    destroy g;
    destroy g;
    v
}
