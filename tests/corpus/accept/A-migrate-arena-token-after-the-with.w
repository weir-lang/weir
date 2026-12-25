// corpus.md §5.K.207 A-migrate-arena-token-after-the-with ✅ R-Migrate: an arena made before the `with` of a `strict` migrating executor serves an allocation after it: its token is not held across a suspension inside
// The `with` gives the task back to the thread it was entered on. Value 5.
//~ OUTCOME value 5
struct N: forget { x: Int }
fn wait[io: Io]() -> Unit { io.readable() }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with io = WorkStealing { wait[io]() };
    let v = with a { new[a.alloc] N { x: 5 } };
    let n = v.x;
    destroy v;
    n
}
