// corpus.md §5.S.2 R-migrate-break-value-out-of-a-migrating-with ❌ R-Migrate: the value of a `break` that leaves the `with` of an executor whose tasks migrate is an `Rc`, which it may carry to another thread
//~ ERROR R-Migrate @5
//~ UNCHECKED violation migration
fn main[al: Alloc]() -> Int {
    let r = loop { with io = WorkStealing { io.readable(); break rc[al](1) } };
    let v = *r;
    destroy r;
    v
}
