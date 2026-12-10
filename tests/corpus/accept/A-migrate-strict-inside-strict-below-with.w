// corpus.md §5.K.13 A-migrate-strict-inside-strict-below-with ✅ R-Migrate: an outer `WorkStealing` whose first S edge is taken inside an inner moved body: only the frames up to the outer `with` in `go` move, and `main`'s `Rc` after `go()` stays on its thread (decision 13680; review probe a5b.w)

fn hop2[a: Io]() -> Unit {
    with b = WorkStealing { b.readable(); a.readable() }
}
fn go() -> Unit {
    with a = WorkStealing { hop2[a]() }
}
fn main[al: Alloc]() -> Int {
    let r = rc[al](1);
    go();
    let v = *r;
    destroy r;
    v
}
