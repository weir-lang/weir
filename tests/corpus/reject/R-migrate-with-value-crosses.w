// corpus.md §5.K.13 R-migrate-with-value-crosses ❌ R-Migrate: the value a `WorkStealing` body returns after suspending on it crosses back from the continuation, which may have run on another thread, to the `with`'s caller (decision 13651; review probe r1.w)

//~ ERROR R-Migrate @6
//~ UNCHECKED violation migration
fn main[al: Alloc]() -> Int {
    let r = with io = WorkStealing { io.readable(); rc[al](1) };
    let v = *r;
    destroy r;
    v
}
