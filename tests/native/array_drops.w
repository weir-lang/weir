// Destroying arrays natively (`arrays.rs`): an array of structs with drop glue runs each
// element's glue in index order, also inside a struct field, a box, an enum payload and a
// generic instance; `array_replace` hands the old element to its caller, whose own `destroy`
// runs its glue; an array of boxes frees each.
struct Noisy: destruct { id: Int } drop {
    if id_is(self.id, 0) { event("drop 0") } else {
    if id_is(self.id, 1) { event("drop 1") } else {
    if id_is(self.id, 2) { event("drop 2") } else {
    if id_is(self.id, 3) { event("drop 3") } else { event("drop other") } } } }
}
struct Holder: destruct { k: Int, xs: Array[2] Noisy }
struct Leaf: forget { v: Int }
enum Bag: destruct { Full(Array[2] Noisy), Empty }

fn id_is(a: Int, b: Int) -> Bool { a == b }

fn mk(id: Int) -> Noisy { Noisy { id: id } }

fn take<T: destruct>(xs: Array[3] T) -> Unit { destroy xs }

fn main[al: Alloc, f: Free, p: Panic]() -> Int {
    let xs = [mk(0), mk(1), mk(2)];
    event("replace");
    let old = array_replace[p](&mut xs, 1usize, mk(3));
    destroy old;
    event("array");
    destroy xs;
    event("field");
    let h = Holder { k: 5, xs: [mk(1), mk(0)] };
    destroy h;
    event("box");
    let b = new[al] Holder { k: 6, xs: [mk(2), mk(3)] };
    destroy[f] b;
    event("enum");
    let e = Full([mk(3), mk(1)]);
    destroy e;
    event("generic");
    take<Noisy>([mk(2), mk(1), mk(0)]);
    event("boxes");
    let leaves = [new[al] Leaf { v: 1 }, new[al] Leaf { v: 2 }];
    let s = array_ref[p](&leaves, 1usize);
    let v = (**s).v;
    destroy[f] leaves;
    event("end");
    v
}
