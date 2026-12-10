// corpus.md §5.L.3 R-loop-origin-backedge ❌ R-Escape

// At the back edge `r` borrows `y`, which the next iteration moves before reading through `r` (object-liveness monitor). At the back edge `r` borrows `y`; the next iteration moves `y` into `t` and then reads through `r`.
//~ ERROR R-Escape @13
//~ UNCHECKED violation object-liveness
struct G: forget { v: Int }
fn main() -> Int {
    let x = G { v: 1 };
    let y = G { v: 2 };
    let r = &x;
    loop {
        let t = y;
        let k = r.v;
        y = t;
        r = &y;
    }
}
//| let r = &x;
//| loop { let t = y; let k = r.v; y = t; r = &y; }
