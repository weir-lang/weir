// corpus.md §5.T A-shape-ref-whole-read-replace ✅ Through a `Ref[r]`, a `copy` enum is read whole and replaced whole, and matched by borrow with `_` payloads
//~ OUTCOME value 9
enum Opt: forget copy { Full(Int), Empty }
struct Cell: forget copy { slot: Opt }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let c = alloc_ref(a, Cell { slot: Full(4) });
    let is_some = match &c.slot { Full(_) => 1, Empty => 0 };
    let v = match c.slot { Full(x) => x, Empty => 0 };
    c.slot = Full(v +% 4);
    let v2 = match c.slot { Full(x) => x, Empty => 0 };
    is_some +% v2
}
