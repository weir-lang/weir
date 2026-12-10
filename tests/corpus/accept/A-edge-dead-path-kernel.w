// corpus.md §5.Q A-edge-dead-path-kernel ✅ An abort point after a `raise` that never resumes takes no path, so the linear value live there is judged nowhere
// After `c.throw("a")`, whose `raise` clause never resumes, the rest of the `with` body is dead: the abort at `c.throw("b")` is never taken, and a path never taken ends nothing (R-Edge clauses 3 and 5), as a block end on a dead path judges nothing. R-Edge @10 until decision 3060: before it, `k` was judged at the abort point before asking whether the point is reached. Inside Kernel W (W₂), whose proved checker check₂ checks no dead code either.
//~ OUTCOME value 0
struct L: linear {}
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn main() -> Int {
    with c = Catch {
        c.throw("a");
        let k = L {};
        c.throw("b");
        discard k;
        0
    }
}
