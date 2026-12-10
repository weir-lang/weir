// corpus.md §5.L.4 A-loop-reinit-borrow ✅ R-Escape

// Each iteration moves `x`, assigns it again and re-borrows it before the next read through `r` (`unwind "done"`).
struct B: forget { v: Int }
fn main[t: Throw]() -> Int {
    let x = B { v: 1 };
    let i = 0;
    let r = &x;
    loop {
        let k = r.v;
        let m = x;
        x = B { v: m.v +% k };
        r = &x;
        i = i +% 1;
        if i == 3 { t.throw("done") } else { () };
    }
}
