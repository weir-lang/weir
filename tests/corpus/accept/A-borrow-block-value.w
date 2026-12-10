// corpus.md §5.K.4 A-borrow-block-value ✅ R-Escape

// The inner block yields an `Int` read through `r`. A value carries no origin. The inner block yields an `Int` read through `r`; a value carries no origin, so nothing escapes (R-Escape).
//~ OUTCOME value 1
fn main() -> Int {
    let v = { let x = 1; let r = &x; { *r } };
    v
}
//| let v = { let x = 1; let r = &x; { *r } }; v
