// corpus.md §5.U R-continue-backedge-origin ❌ R-Escape
//~ ERROR R-Escape @17
//~ UNCHECKED violation object-liveness

// `r = &y` before `continue` carries `y`'s origin along the `continue` back edge to the loop head; on the next iteration `y` is moved before `r.v` is read (R-Escape).
struct G: forget { v: Int }
fn main() -> Int {
    let x = G { v: 1 };
    let y = G { v: 2 };
    let r = &x;
    loop {
        if coin() {
            r = &y;
            continue
        } else {
            let t = y;
            let k = r.v;
            y = t;
            break k
        }
    }
}
