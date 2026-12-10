// corpus.md §5.T A-shape-glue-self-borrow-write-before ✅ R-shape-glue-self-borrow-write's neighbour
// The write through `q` comes before the payload borrow (decision 318).
//~ OUTCOME value 0
enum Opt: forget copy { Full(Str), Empty }
struct S: destruct { e: Opt } drop {
    let q = &mut self;
    q.e = Empty;
    match &mut self.e {
        Full(p) => event(*p),
        Empty => (),
    }
}
fn main() -> Int {
    let s = S { e: Full("x") };
    destroy s;
    0
}
