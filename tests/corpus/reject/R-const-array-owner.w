// corpus.md §5.W.16 R-const-array-owner ❌ W-Const: an array of owners, a struct holding one, and an array of a struct with a home are not frozen (decision 8930)
// `BOXES`' elements are `Box`es, which would hold storage in `ct`, ending with the evaluation; `HELD` may hold a struct holding an array of them; `HOMED`'s element type has a home. Each is W-Const at its type (clause 1), the message naming the part that is not frozen and the rewrite, a function building the value at each use. Static only.
// --- shared setup ---
struct P: forget { x: Int }
struct Held: forget { ps: Array[2] Box[heap] P }
struct Homed: destruct { b: Box[home] P, o: Pool }
fn held() -> Option<Held> { None<Held> }
fn homed() -> Option<Array[1] Homed> { None<Array[1] Homed> }
// --- case ---
//~ ERROR W-Const @13
//~ ERROR W-Const @14
//~ ERROR W-Const @15
const BOXES: Array[2] Box[ct] P = [new[Alloc] P { x: 1 }, new[Alloc] P { x: 2 }];
const HELD: Option<Held> = held();
const HOMED: Option<Array[1] Homed> = homed();
fn main() -> Int { 1 }
//| const BOXES: [Box<P>; 2] = [Box::new(P { x: 1 }), Box::new(P { x: 2 })];
