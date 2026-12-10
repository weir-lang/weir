// corpus.md §5.O.8 R-migrate-box-free-token-callee ❌ R-Bound

// The reported program: R-migrate-box-free-token inside `fn h[io: Io, a: Alloc, fr: Free](n: Int)`, with `io.readable() on_abort { destroy b }`, called as `h[io, a, fr](1)` under `WorkStealing` and `MyFree[f]`. `h` infers `any` for `io`, which `WorkStealing` does not satisfy, as for an `fr.free(1)` written after the suspension (migration monitor).
//~ ERROR R-Bound @16
//~ UNCHECKED violation migration
struct P: forget { x: Int }
handler MyFree[b: Free](tag: Int) for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
fn h[io: Io, a: Alloc, fr: Free](n: Int) -> Int {
    let b = new[a] P { x: n };
    io.readable() on_abort { destroy b };
    let m = b.x;
    destroy b;
    m
}
fn main[a: Alloc, f: Free]() -> Int {
    with io = WorkStealing { with fr = MyFree[f](0) { h[io, a, fr](1) } }
}
