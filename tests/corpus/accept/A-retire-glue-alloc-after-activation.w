// corpus.md §5.P.2 A-retire-glue-alloc-after-activation ✅ R-retire-glue-bound's `Blob`, allocated inside `with s { … }` and destroyed after the activation ends with `main`'s root `Alloc`, which serves the heap at kind `tail` and satisfies the glue's bound

// Value `()`, trace `glue`. Glue that allocates infers `alloc: tail`; destroyed after the arena's activation with the root `Alloc`, which serves the heap at kind `tail`, it satisfies it. Retired, it would not: a budget's `Alloc` has its declared `fallible` kind (R-retire-glue-bound).
//~ OUTCOME value ()
//~ TRACE glue
struct Blob: destruct { n: Int } drop[a: Alloc] { alloc_raw<Int>[a](1usize); event("glue") }
fn main[a: Alloc]() -> Unit {
    let s = arena[a]();
    let b = with s { Blob { n: 1 } };
    destroy[a] b
}
