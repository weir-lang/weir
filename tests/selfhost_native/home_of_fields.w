// A literal lives in the region its fields say, not in the one its function builds in: the heap's
// boxes in a list made where `_` is an arena's go back to the heap, and none is left.
//~ OUTCOME value 11
struct Item: destruct { n: Int }
struct Pair: destruct { a: Box[home] Item, b: Option<Box[home] Item> }
fn made<r: region>[a: Alloc, h: Alloc[r], f: Free[r]](n: Int) -> Int {
    let near = new[a] Item { n: n };
    let far = Pair { a: new[h] Item { n: n +% 1 }, b: Some<Box[r] Item>(new[h] Item { n: 3 }) };
    let s = near.n +% far.a.n;
    destroy near;
    destroy far;
    s
}
fn main[al: Alloc, f: Free]() -> Int {
    let a = arena[al]();
    let s = with a { made[a.alloc, al, f](5) };
    destroy a;
    s
}
