// corpus.md §5.D.1 R-pool-struct-two-owners ❌ R-Home
// A struct whose home one pool field owns holds a second owner: only one owner field owns a home.
//~ ERROR R-Home @6
//~ ERROR R-Home @9
struct Node: forget copy { key: Int }
struct Two: destruct { a: Pool, b: Pool, head: Option<Gen[home] Node> }
fn main[al: Alloc]() -> Int {
    let p = pool[al]();
    let t = Two { a: p, b: pool[al](), head: None<Gen[p] Node> };
    destroy t;
    0
}
//~ UNCHECKED violation region-identity
