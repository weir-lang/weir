// corpus.md §5.L.17 R-tracked-fn-param-narrower ❌ W-Type

// A callback consumes its parameter: `call` hands it an owner holding a `File`, which a closure taking bare `Tracked` would release without `Fs` (ambient monitor).
//~ ERROR W-Type @13
//~ UNCHECKED violation ambient
effect Fs { tail op close(fd: Int) -> Unit; }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn call[al: Alloc](f: fn(Tracked[File]) -> Unit) -> Unit {
    let t = tracked_arena[al]();
    let x = alloc_ref(t, File { fd: 1 });
    f(t)
}
fn main[al: Alloc]() -> Unit { call[al](|t: Tracked| -> Unit { destroy t }) }
//| fn call(f: fn(Tracked[File]) -> Unit) -> Unit {
//|     let t = tracked_arena();
//|     let x = alloc_ref(t, File { fd: 1 });
//|     f(t)
//| }
//| fn main() -> Unit { call(|t: Tracked| -> Unit { destroy t }) }
