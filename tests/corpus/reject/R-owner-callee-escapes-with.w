// corpus.md §5.K.14 R-owner-callee-escapes-with ❌ R-Escape

// A callee's result arena depends on the instance of the backing it was built over, whose clauses perform on `fs`; allocating through it after the `with` and releasing it run that backing's clauses on an ended instance (R-Escape, ambient monitor). Rewritten over a region owner from the budget case R-budget-callee-escapes-with.
//~ ERROR R-Escape @18
//~ ERROR R-Escape @19
//~ ERROR R-Escape @20
//~ UNCHECKED violation ambient
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs shared { tail close(fd: Int) { event("close") } }
handler FsAlloc[up: Alloc, fs: Fs] for Alloc region up {
    tail alloc(l: Layout) { fs.close(1); up.alloc(l) }
    tail free(m: Mem[_]) { fs.close(2); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct N: forget { x: Int }
fn mk[c: Alloc]() -> Arena { arena[c]() }
fn main[al: Alloc]() -> Unit {
    let a = with fs = FsLog { with h = FsAlloc[al, fs] { mk[h]() } };
    let p = alloc_ref(a, N { x: 1 });
    destroy a
}
//| let a = with FsLog { with FsAlloc { mk() } };
