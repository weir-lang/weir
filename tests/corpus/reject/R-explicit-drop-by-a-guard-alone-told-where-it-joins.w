// corpus.md §5.K.208 R-explicit-drop-by-a-guard-alone-told-where-it-joins ❌ W-ExplicitDrop: the guard destroys `g` where `c.throw` leaves, and nothing does where the body ends: told where the two paths meet, and not a second time at the scope's end
// Found by breaking the self-hosted check: with a mutant of `exits` (edge.weir) it told otherwise, and no other case showed it.
//~ ERROR W-ExplicitDrop @9
//~ UNCHECKED outcome
struct G: destruct { n: Int } drop {}
handler Stop for Throw { raise throw(m: Str) { 0 } }
fn main() -> Int {
    let g = G { n: 1 };
    let v = with c = Stop { if true { c.throw("x") } else {} on_abort { destroy g; }; 0 };
    v
}
