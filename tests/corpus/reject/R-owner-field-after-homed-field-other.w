// corpus.md §5.K.47 R-owner-field-after-homed-field-other ❌ R-Home: as A-owner-field-after-homed-field with the owner of another pool: the owner field's region differs from the home the earlier field fixed
// (kills `src/check/expr.rs:1185:39: replace match guard h != r with false` and `src/check/expr.rs:1185:41: replace != with ==` in `Checker<'p>::check_payload`) Static only.
//~ ERROR R-Home @9
struct Node: forget copy { key: Int }
struct Cache: destruct { head: Option<Gen[home] Node>, nodes: Pool }
fn main[al: Alloc]() -> Int {
    let p = pool[al]();
    let q = pool[al]();
    let c = Cache { head: None<Gen[p] Node>, nodes: q };
    destroy c;
    destroy p;
    1
}
