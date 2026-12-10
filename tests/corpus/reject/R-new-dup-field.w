// corpus.md §5.L.12 R-new-dup-field ❌ W-Arity, W-Name

// `new` gives `a` twice and `n` never.
//~ ERROR W-Arity @9
//~ ERROR W-Name @9
//~ UNCHECKED ill-formed
struct S: forget { a: Int, n: Int }
fn main[alloc: Alloc, fr: Free]() -> Int {
    let s = new[alloc] S { a: 1, a: 2 };
    destroy s;
    0
}
//| fn main[alloc: Alloc, fr: Free]() -> Int {
//|     let s = new[alloc] S { a: 1, a: 2 };
//|     destroy s;
//|     0
//| }
