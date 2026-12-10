// corpus.md §5.K.4 A-borrow-through-ref ✅ R-Escape

// `&r.x` reaches through the borrow `r`, so its origin is `s`, declared outside the block. The interpreter resolves the borrow to `s.x` when it is taken.
//~ OUTCOME value 1
struct S: forget { x: Int }
fn main() -> Int {
    let s = S { x: 1 };
    let b = { let r = &s; &r.x };
    *b
}
//| let s = S { x: 1 }; let b = { let r = &s; &r.x }; *b
