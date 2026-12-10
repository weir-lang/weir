// corpus.md §5.W.2 R-alloc-free-twice ❌ W-Move: a delegating `free` gives its block back twice; the block is a linear `Mem[_]`, consumed by the first `up.free(m)`

// Found by mutation (`WEIR_MUT_SEED=1` mutant 147913 on A-rc-field-free, expr-replace): when `free` took a copyable `Ptr[_] u8`, safe code could hand the same block back twice, a double free the root's `free` reports (`raw`). A block is now a linear value that names its storage, so the second `free` uses a moved value (decision 653).
//~ ERROR W-Move @14
//~ UNCHECKED violation raw
struct S: destruct {
    r: Rc[home] Int,
}

handler MyAlloc[up: Alloc] for Alloc region up {
    fallible alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) {
        up.free(m);
        up.free(m)
    }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}

fn main[alloc: Alloc]() -> Int {
    with a = MyAlloc[alloc] {
        let s = S { r: rc[a](5) };
        destroy s;
        1
    }
}
