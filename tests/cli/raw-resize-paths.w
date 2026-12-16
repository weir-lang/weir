// The mutation fuzzer's mutant 56217 of A-arena-resize-memory-returned (`WEIR_MUT_SEED=4242`):
// each of 20 iterations makes a choice, so the paths outnumber any budget (it deferred a
// `Nursery` child, retired with the `Spawn` stack, decision 13500), and allocates a 2²⁰-slot
// raw block it shrinks and grows back. A raw allocation made, regrew and released a value per
// slot, 0.4 s a path; its slots are now only those written.
fn main[al: Alloc]() -> Int {
    let i = 0;
    let n = 0;
    if coin() {
        loop {
            if i == 20 { break } else { () };
            if coin() {
                let held: Array[4096] u8 = array_repeat(0u8, 4096);
            } else { () };
            let s = arena[al]();
            with s {
                let x = alloc_raw<u8>[s.alloc](1048576usize);
                let a = unsafe { resize_raw[s.alloc](x, 1048576usize, 8usize) };
                let b = unsafe { resize_raw[s.alloc](x, 8usize, 1048576usize) };
                if a { if b { n = n +% 1 } else { () } } else { () }
            };
            destroy s;
            i = i +% 1
        };
    } else { () };
    n
}
