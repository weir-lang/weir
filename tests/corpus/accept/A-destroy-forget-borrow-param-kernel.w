// corpus.md §5.K.150 A-destroy-forget-borrow-param-kernel ✅ W-ExplicitDrop: `destroy x` and `forget x` of a borrow parameter end nothing the borrow does not own
// A shared borrow is a copy value whose destruction is `forget`, so destroying or forgetting it is a no-op weir and `KW.check` accept. `check₂` (the model's proved checker) consumed only an owned `.loc` entry and rejected both (decision 1510's W₄ stricter case); since decision 1720 its `destroy`/`forget` arms take a `.ref` entry as a no-op, proved sound (`takeVar` copies the borrow, `destroyV`/`leak` of one do nothing), so all three agree.
//~ OUTCOME value 1
fn f(x: &Int) -> Unit { destroy x }
fn g(x: &Int) -> Unit { forget x }
fn main() -> Int { let a = 1; f(&a); g(&a); a }
