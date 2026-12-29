// corpus.md §5.K.17 R-migrate-once-param-of-handler-type ❌ R-Migrate: a `once` op of an outer handler takes the type that its `with` gives the handler, which may not cross (R-Migrate clause 11, decision 17057)
//~ ERROR R-Migrate @16
//~ UNCHECKED violation migration
effect Takes<V> {
    once op take(x: V) -> Unit;
}
handler Ends<V: drops {fr}>[fr: Free[heap]] for Takes<V> {
    once take(x: V) cont k {
        destroy x;
        resume k(())
    }
}
fn main[al: Alloc, fr: Free]() -> Int {
    with a = Ends<Rc[heap] Int>[fr] {
        with io = WorkStealing {
            io.readable();
            a.take(rc[al](1));
            0
        }
    }
}
