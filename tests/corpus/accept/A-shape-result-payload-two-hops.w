// corpus.md §5.K A-shape-result-payload-two-hops ✅ R-ShapeStable: a result with no declared origins may borrow into the payload of `**p`, two borrows down from parameter `p` (decision 5340): the caller ties it to its own variant node of `e`. Formerly R-ShapeStable at `get`.
//~ OUTCOME value 4
enum Opt: forget copy { Full(Int), Empty }
fn get(p: &&Opt, d: &Int) -> &Int {
    match &**p {
        Full(x) => x,
        Empty => d,
    }
}
fn main() -> Int {
    let e = Full(4);
    let d = 0;
    let q = &e;
    let r = get(&q, &d);
    *r
}
