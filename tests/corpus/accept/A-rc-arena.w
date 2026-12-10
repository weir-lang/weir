// corpus.md §5.K.14 A-rc-arena ✅ An `Rc` in an arena: the cell comes from the arena's storage, and `destroy` decrements to zero and frees through the arena (value 9)
//~ OUTCOME value 9
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let c = with a { rc[a.alloc](P { x: 9 }) };
    let x = c.x;
    destroy[] c;
    destroy a;
    x
}
//| struct P: forget { x: Int }
//| fn main() -> Int with Alloc {
//|     let a = arena();
//|     let c = with a { rc(P { x: 9 }) };
//|     c.x
//| }
