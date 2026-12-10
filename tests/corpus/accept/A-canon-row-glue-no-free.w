// corpus.md §5.K.168 A-canon-row-glue-no-free ✅ R-canon-row-free-region's neighbour: the argument's glue frees nothing and writes an event, so the installation's arena `free` is never asked for a region
// Decision 2701. The pool check of the declaration finds no unowned free and no glue capability serving a region; the clause runs `G`'s glue (trace `g`).
//~ OUTCOME value 1
//~ TRACE g
effect Consume<Self_> { tail op consume(x: Self_) -> Unit row { Free }; }
handler DropIt<T>[fr: Free] for Consume<T> { tail consume(x: T) { destroy x } }
struct G: destruct { x: Int } drop { event("g") }
canon Consume<G> = DropIt<G>;
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let n = with a {
        with h = canon Consume<G>[a.free] { h.consume(G { x: 5 }) };
        1
    };
    destroy a;
    n
}
