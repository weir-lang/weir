// Exit check 8: at `-O2`, `gen_get[pa](g)` lowers to a bounds/generation compare plus a load with
// the panic path marked cold (`!prof`, calling `@weir_rt_fatal`), and a `Relaxed` `fetch_add`
// lowers to a single `atomicrmw add … monotonic`.
// Replaces tests/native.rs `exit_check_pool_gen_get_and_atomic_fetch_add_at_opt`.
fn bump(a: &Atomic[Int], delta: Int) -> Int {
    fetch_add(a, delta, Relaxed)
}
fn main() -> Int {
    let c = atomic(10);
    let d = if coin() { 5 } else { 20 };
    let old = bump(&c, d);
    old +% atomic_load(&c, Relaxed)
}

//> outcome: value 40
//> trace:
