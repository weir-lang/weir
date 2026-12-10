// corpus.md §5.P R-bound-body-s-edge ❌ R-FFI-Unwind

// `fn f[io: Io]() -> Unit { let g = || -> Unit { io.readable() }; run(g) }` with `extern "C" fn run`: the callback's S edge crosses a foreign frame, and no kind removes an S edge, so the failure's only fact is fixed and it stays a body diagnostic of `f`, unreached as `f` is.
//~ ERROR R-FFI-Unwind @8
extern "C" fn run(g: fn() -> Unit) -> Unit { g() }
fn f[io: Io]() -> Unit {
    let g = || -> Unit { io.readable() };
    run(g)
}
fn main() -> Int { 1 }
