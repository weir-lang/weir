// `--tsan` instruments emitted code: the user function's machine code calls the tsan runtime, and
// the binary runs as the interpreter does.
// Replaces tests/native.rs `tsan_build_instruments_emitted_code`.
fn bump(a: &Atomic[Int], delta: Int) -> Int {
    fetch_add(a, delta, Relaxed)
}
fn main() -> Int {
    let c = atomic(10);
    let old = bump(&c, 5);
    old +% atomic_load(&c, Relaxed)
}

//> outcome: value 25
//> trace:
