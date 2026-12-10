// corpus.md §5.L.3 A-loop-borrow-backedge ✅ R-Escape

// `r` borrows `x` on entry and `y` from the back edge; neither moves, so every iteration may read through it (`unwind "done"`).
//~ OUTCOME unwind "done"
struct G: forget { v: Int }
fn main[t: Throw]() -> Int {
    let x = G { v: 1 };
    let y = G { v: 2 };
    let r = &x;
    loop {
        let k = r.v;
        r = &y;
        if k == 2 { t.throw("done") } else { () };
    }
}
