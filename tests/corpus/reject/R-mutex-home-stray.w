// corpus.md §5.K.54 R-mutex-home-stray ❌ W-Name: `home` names a `Mutex` payload's region only inside a payload that holds its home's owner
// (kills `src/check/places.rs:663:29: replace -= with += in Checker<'p>::check_regions_named`, `src/check/places.rs:663:29: replace -= with /= …`, `src/check/places.rs:696:20: replace match guard … with true in Checker<'p>::mutex_homes` and `src/check/places.rs:697:21: replace && with || in Checker<'p>::mutex_homes`) `Node` holds no owner, so `Mutex[Node[home]]` binds no `home`; beside `Mutex[Cache[home]]`, `Gen[home] Node` names a `home` no mutex binds (R-Home clause 15).
//~ ERROR W-Name @8
//~ ERROR W-Name @9
struct Node: forget copy { key: Int, next: Option<Gen[home] Node> }
struct Cache: destruct { nodes: Pool, head: Option<Gen[home] Node> }
struct Two<A, B>: destruct { a: A, b: B }
fn f(m: &Mutex[Node[home]]) -> Unit { () }
fn g(m: &Two<Mutex[Cache[home]], Gen[home] Node>) -> Unit { () }
fn main() -> Unit { () }
