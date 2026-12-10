// corpus.md §5.K.34 A-framealloc-tail-resume-variant-view ✅ R-FrameAlloc: a `resume` in either branch of a variant view returned by a clause is in tail position
// `return match &m { [v](p) => resume k(1), _ => resume k(2) }`: a `return`'s operand is the clause's value, and both branches of the view are its tail, so `Pick` needs no `Alloc` (R-FrameAlloc clause 7). Value 1. (kills `src/check/walk.rs:178:13: delete match arm ExprKind::VariantMatch{then, otherwise, ..} in drive_positions::tail`)
//~ OUTCOME value 1
effect E { once op a(x: Int) -> Int; }
enum M: forget copy { One(Int), Zero }
handler Pick for E {
    once a(x: Int) cont k {
        let m = One(x);
        comptime for v in variants<M>() {
            return match &m { [v](p) => resume k(1), _ => resume k(2) }
        };
        resume k(0)
    }
}
fn main() -> Int { with p = Pick { p.a(5) } }
