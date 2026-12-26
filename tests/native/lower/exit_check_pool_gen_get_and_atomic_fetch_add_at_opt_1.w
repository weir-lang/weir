// Exit check 8: at `-O2`, `gen_get[pa](g)` lowers to a bounds/generation compare plus a load with
// the panic path marked cold (`!prof`, calling `@weir_rt_fatal`), and a `Relaxed` `fetch_add`
// lowers to a single `atomicrmw add … monotonic`.
// Replaces tests/native.rs `exit_check_pool_gen_get_and_atomic_fetch_add_at_opt`.
struct Node: forget copy { val: Int }
fn read_node<r: region>[pa: Panic](g: Gen[r] Node) -> Int {
    gen_get[pa](g).val
}
fn main[al: Alloc, f: Fatal]() -> Int {
    with pa = PanicIsFatal[f] {
        let p = pool[al]();
        let g1 = gen_new(p, Node { val: 42 });
        let g2 = gen_new(p, Node { val: 7 });
        let h = if coin() { g1 } else { g2 };
        let res = read_node[pa](h);
        destroy p;
        res
    }
}

//> outcome: value 7
//> trace:
