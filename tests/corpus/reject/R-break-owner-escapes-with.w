// corpus.md §5.U R-break-owner-escapes-with ❌ R-Escape
//~ ERROR R-Escape @17
//~ ERROR R-Escape @18
//~ ERROR R-Escape @19
//~ UNCHECKED violation ambient

// `break arena[h]()` crosses the `with`s of `fs` and of the arena's backing `h`, whose clauses perform on `fs`: `cross_with_exits` runs `with_exit` on the `break` value, rejecting the owner, which depends on `h`'s instance (R-Owner clause 5), past its `with`; its allocation and release then run `h`'s clauses on an ended instance (R-Escape, ambient monitor). Rewritten over a region owner from the budget case R-break-budget-escapes-with.
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs shared { tail close(fd: Int) { event("close") } }
handler FsAlloc[up: Alloc, fs: Fs] for Alloc region up {
    tail alloc(l: Layout) { fs.close(1); up.alloc(l) }
    tail free(m: Mem[_]) { fs.close(2); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct N: forget { x: Int }
fn main[al: Alloc]() -> Unit {
    let a = loop { with fs = FsLog { with h = FsAlloc[al, fs] { break arena[h]() } } };
    let p = alloc_ref(a, N { x: 1 });
    destroy a
}
