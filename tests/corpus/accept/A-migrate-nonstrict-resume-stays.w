// corpus.md §5.K.13 A-migrate-nonstrict-resume-stays ✅ R-Migrate: a `WorkStealing` body suspends on an outer `LocalExecutor`, which resumes it without moving it: the frames below the `with`, `main`'s `Rc` among them, stay on their thread (decision 13650; review probe h2.w)

fn hop[o: Io]() -> Unit {
    with io = WorkStealing { io.readable(); o.readable() }
}
fn main[al: Alloc]() -> Int {
    with lo = LocalExecutor {
        let r = rc[al](1);
        hop[lo]() on_abort { destroy r };
        let v = *r;
        destroy r;
        v
    }
}
