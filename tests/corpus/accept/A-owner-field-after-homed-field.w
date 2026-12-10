// corpus.md §5.K.47 A-owner-field-after-homed-field ✅ R-Home: a homed field written before the owner field fixes the home, and the owner local of that same region agrees with it
// (kills `src/check/expr.rs:1185:39: replace match guard h != r with true` and `src/check/expr.rs:1185:41: replace != with ==` in `Checker<'p>::check_payload`) Value 1.
//~ OUTCOME value 1
struct Node: forget copy { key: Int }
struct Cache: destruct { head: Option<Gen[home] Node>, nodes: Pool }
fn main[al: Alloc]() -> Int {
    let q = pool[al]();
    let c = Cache { head: None<Gen[q] Node>, nodes: q };
    destroy c;
    1
}
