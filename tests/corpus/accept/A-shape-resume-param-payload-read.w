// corpus.md §5.T A-shape-resume-param-payload-read ✅ R-shape-resume-param-payload's neighbour: the clause reads the payload and hands back its other parameter
//~ OUTCOME value 4
enum Opt: forget copy { Full(Int), Empty }
effect E { linear op pick(o: &Opt, d: &Int) -> &Int; }
handler H for E { linear pick(o: &Opt, d: &Int) cont k { match &*o { Full(p) => { let n = *p; resume k(d) }, Empty => resume k(d) } } }
fn main() -> Int {
    let e = Full(4);
    let z = 0;
    with h = H {
        let r = h.pick(&e, &z);
        *r +% 4
    }
}
