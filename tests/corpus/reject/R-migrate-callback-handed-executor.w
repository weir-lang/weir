// corpus.md §5.O.7 R-migrate-callback-handed-executor ❌ R-Bound: decision 2180's shape in the executor form: the closure `apply` runs suspends on `main`'s `WorkStealing` while `apply` holds an arena over the exclusive `Tr` (review probe w2180.w)

//~ ERROR R-Bound @17
//~ UNCHECKED violation migration
handler Tr[up: Alloc](tag: Int) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn apply(a: Arena, f: fn(Arena) -> Int) -> Int { f(a) }
fn handed[al: Alloc, io: Io]() -> Int {
    with t = Tr[al](0) {
        let a = arena[t]();
        apply(a, |b: Arena| -> Int { with b { let x = rc[b.alloc](5); destroy x; }; io.readable(); 0 })
    }
}
fn main[al: Alloc]() -> Int { with ws = WorkStealing { handed[al, ws]() } }
