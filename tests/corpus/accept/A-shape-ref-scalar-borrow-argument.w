// corpus.md §5.T A-shape-ref-scalar-borrow-argument ✅ A borrow through a `Ref[r]` of a field holding no enum may be passed on, and a `Ref`'s enum is matched by value
//~ OUTCOME value 7
enum Opt: forget copy { Full(Int), Empty }
struct Cell: forget copy { n: Int, slot: Opt }
fn get(p: &Int) -> Int { *p }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let c = alloc_ref(a, Cell { n: 3, slot: Full(4) });
    let s = match c.slot { Full(x) => x, Empty => 0 };
    get(&c.n) +% s
}
