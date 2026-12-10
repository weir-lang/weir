// corpus.md §5.K.47 R-owner-field-block-owner ❌ R-Home: as A-owner-field-new-owner with the new owner inside a block: an owner field takes an owner local or an owner creation, never another expression yielding an owner
// (kills `src/check/expr.rs:1172:22: replace match guard super::block::owner_new(x) with true` in `Checker<'p>::check_payload` and `src/check/block.rs:761:5: replace owner_new -> bool with true`) Static only.
//~ ERROR R-Home @7
struct Node: forget copy { key: Int }
struct Cache: forget { a: Arena, head: Option<Ref[home] Node> }
fn main[al: Alloc]() -> Int {
    let c = Cache { a: { arena[al]() }, head: return 1 };
    2
}
