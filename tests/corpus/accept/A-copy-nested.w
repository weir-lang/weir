// corpus.md §5.K.3 A-copy-nested ✅ R-Kinds

// a bitcopy struct may have bitcopy struct fields, and its values are copied, not moved.
//~ OUTCOME value 2
struct P: forget copy { x: Int }
struct Q: forget copy { p: P }
fn main() -> Int { let q = Q { p: P { x: 1 } }; let a = q; let b = q; a.p.x +% b.p.x }
//| struct P: forget copy { x: Int }
//| struct Q: forget copy { p: P }
//| let q = Q { p: P { x: 1 } }; let a = q; let b = q; a.p.x + b.p.x   // value 2
