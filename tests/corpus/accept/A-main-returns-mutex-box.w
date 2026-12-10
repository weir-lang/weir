// corpus.md §5.K.24 A-main-returns-mutex-box ✅ A-main-returns-heap-box with the box inside a `Mutex`
// The root owns what a returned `Mutex`'s contents own, so the end-of-run heap sweep does not count the box inside it (decision 335) (kills `src/interp.rs:1750:36: replace match guard !self.mutexes[m].destroyed with false in M<'a, 'p>::owned_objs`, `src/interp.rs:1750:36: delete ! in M<'a, 'p>::owned_objs`). Value `<mutex>`.
//~ OUTCOME value <mutex>
struct P: forget { x: Int }
fn main[al: Alloc[heap]]() -> Mutex[Box[heap] P] { mutex(new[al] P { x: 3 }) }
