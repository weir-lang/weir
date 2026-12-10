// corpus.md §5.K.48 R-shape-payload-result-reborrow-param ❌ R-Loan: a call whose result may borrow into the enum payload its `&` parameter points to ties the result to that variant, so writing the variant through the `&mut` it was lent from ends it
// (kills `src/check/calls.rs:2309:28: delete ! in Checker<'p>::check_fn_call` before decision 7944) a callee declaring no origins may return a borrow into the variant its `&` argument points to: the call ties the result to that variant node (R-ShapeStable clause 7), and `*o = Empty` ends it. Since decision 7944 the operand `o` is the reborrow `&mut *o` (R-Loan clause 14, design decision 86), which `p` holds and the write ends, so R-Loan reports `*p` first and the variant tie's R-Escape adds nothing.
//~ ERROR R-Loan @7
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
fn g(o: &mut Opt) -> &Int { match &*o { Full(p) => p, Empty => loop { () } } }
fn h(o: &mut Opt) -> Int { let p = g(o); *o = Empty; *p }
fn main() -> Int { let e = Full(4); h(&mut e) }
