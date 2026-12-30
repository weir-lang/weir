// corpus.md §5.K.17 R-migrate-callee-abort-past-strict-with ❌ R-Migrate: a function called in a `with` of a `strict` handler aborts past it, with a value that may not go to another thread (R-Migrate clause 4, decision 17056)
//~ ERROR R-Migrate @21
//~ UNCHECKED violation migration
effect Fails {
    raise op fail(x: Rc[heap] Int) -> Unit;
}
handler Reads[fr: Free[heap]] for Fails {
    raise fail(x: Rc[heap] Int) {
        let v = *x;
        destroy x;
        v
    }
}
fn stops[f: Fails, al: Alloc[heap]]() -> Unit {
    f.fail(rc[al](1))
}
fn main[al: Alloc, fr: Free]() -> Int {
    with f = Reads[fr] {
        with io = WorkStealing {
            io.readable();
            stops[f, al]();
            0
        }
    }
}
