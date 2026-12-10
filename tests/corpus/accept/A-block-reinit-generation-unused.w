// corpus.md §5.L.4 A-block-reinit-generation-unused ✅ Outside a loop, a borrow of an earlier value of a block's local may outlive the block unused
// Generation nodes are dead from the start: a use is rejected (R-Escape), so only a loop's back edge, which cannot name the block's nodes, needs them to end (decision 299).
//~ OUTCOME value 0
struct B: forget { v: Int }
fn main() -> Int {
    let x = B { v: 1 };
    let r = &x;
    {
        let m = B { v: 2 };
        r = &m;
        m = m;
    };
    0
}
