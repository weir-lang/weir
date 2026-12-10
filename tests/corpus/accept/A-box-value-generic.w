// corpus.md §5.D A-box-value-generic ✅ A generic `fn boxed<T>[a: Alloc](x: T) -> Box[_] T` boxes a value of its type parameter with `new[a] (x)`; instantiated at `Int` and at a struct with drop glue, whose `drop` runs once when its box is destroyed (value 5, trace `drop`)

// `new[c] (e)` takes any operand type, a type parameter included: `boxed` is checked once with `T` abstract (R-TypeBound clause 3), and each call's box is a `Box[_]` of its argument type. Destroying the `Box[_] G` runs `G`'s glue, then frees the box.
//~ OUTCOME value 5
//~ TRACE drop
struct G: destruct { n: Int } drop { event("drop") }
fn boxed<T>[a: Alloc](x: T) -> Box[_] T { new[a] (x) }
fn main[al: Alloc, fr: Free]() -> Int {
    let bi = boxed<Int>[al](3);
    let bg = boxed<G>[al](G { n: 2 });
    let r = *bi +% bg.n;
    destroy bi;
    destroy bg;
    r
}
//| fn boxed<T>(x: T) -> Box<T> with Alloc { Box::new(x) }
//| let bi = boxed(3); let bg = boxed(G { n: 2 }); *bi + bg.n   // both dropped at the block's end
