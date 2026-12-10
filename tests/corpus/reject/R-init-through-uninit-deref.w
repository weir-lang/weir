// corpus.md §5.W.8 R-init-through-uninit-deref ❌ R-Init: a write through a reference whose target is itself uninitialised
// kills src/check/init.rs:51:25 replace guard with true (init_target_of must then take `*r` as initialising the whole of `r`'s target, not refuse it as writing through `r`, which is uninitialised).
//~ ERROR R-Init @6
fn main() -> Int {
    let r: &mut Int = uninit;
    *r = 1;
    0
}
