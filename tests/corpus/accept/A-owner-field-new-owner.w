// corpus.md §5.K.47 A-owner-field-new-owner ✅ R-Home: an owned struct's owner field takes a new owner, `arena[al]()`, whose fresh region becomes the literal's home (R-Home clause 15)
// (kills `src/check/expr.rs:1172:22: replace match guard super::block::owner_new(x) with false` in `Checker<'p>::check_payload`) The homed field's value is `return 1`, of type `!`, which names no region: the fresh region has no name a value could be built in. Value 1.
//~ OUTCOME value 1
struct Node: forget copy { key: Int }
struct Cache: forget { a: Arena, head: Option<Ref[home] Node> }
fn main[al: Alloc]() -> Int {
    let c = Cache { a: arena[al](), head: return 1 };
    2
}
