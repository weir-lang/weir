// corpus.md §5.K.208 A-move-by-a-guard-alone-of-a-value-owed-nothing ✅ W-Move: as R-explicit-drop-by-a-guard-alone-told-where-it-joins with a `G` that has no drop, which owes nothing on the path that keeps it; `v`, bound after the join, is whole
// Found by breaking the self-hosted check: with a mutant of `doubted` (edge.weir) it told otherwise, and no other case showed it.
//~ OUTCOME value 0
struct G: destruct { n: Int }
handler Stop for Throw { raise throw(m: Str) { 0 } }
fn main() -> Int {
    let g = G { n: 1 };
    let v = with c = Stop { if true { c.throw("x") } else {} on_abort { destroy g; }; 0 };
    v
}
