// corpus.md §5.K.6 R-closure-param-store ❌ R-Escape

// A closure cannot store its parameter's borrow into a capture (borrow-liveness monitor). The closure stores its parameter's borrow into captured `s`, which it does not own. Decision 435: closures are summarised, so the escape is R-Escape where the closure runs.
//~ ERROR R-Escape @10
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
fn main() -> Int {
    let outer = 0;
    let s = S { r: &outer };
    let f = |p: &Int| -> Unit { s.r = p };
    { let inner = 1; f(&inner) };
    *s.r
}
//| let f = |p: &Int| -> Unit { s.r = p };
