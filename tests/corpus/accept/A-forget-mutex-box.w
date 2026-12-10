// corpus.md §5.K.33 A-forget-mutex-box ✅ `forget` of a `Mutex` leaks what its contents own, so the end-of-run heap sweep does not count the box inside it
// (kills `src/interp/drop.rs:335:13: delete match arm Value::Mutex(m) in M<'a, 'p, 't>::leak`) `forget m` gives up the `Mutex` and the `Box[heap] P` it holds; without the `Mutex` arm the box stays live and unleaked, and the heap sweep reports it (explicit-drop). Value 1.
//~ OUTCOME value 1
struct P: forget { x: Int }
fn main[al: Alloc[heap]]() -> Int {
    let m = mutex(new[al] P { x: 3 });
    forget m;
    1
}
