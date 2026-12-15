// corpus.md §5.O.7 A-migrate-callback-handed-owner-portable ✅ R-migrate-callback-handed-owner's neighbours: an arena over a portable backing handed to the migrating closure (the caller's or the callee's own), one over `Tr` made after the migration, and one over `Tr` handed to a closure that waits on `LocalExecutor`
// What `apply` hands its callback is pinned, so it must be portable only where the closure supplied may move the task (decision 2180): `al`'s inferred bound becomes `portable`, which the root's `Alloc` is; `before` migrates before `Tr` exists; `local`'s closure never moves the task. Value 10.
//~ OUTCOME value 10
effect Peek { tail op peek() -> &Int; }
handler P(n: Int, mut b: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn apply(a: Arena, f: fn(Arena) -> Int) -> Int { f(a) }
fn make[t: Alloc](f: fn(Arena) -> Int) -> Int { apply(arena[t](), f) }
fn portable[al: Alloc]() -> Int {
    let a = arena[al]();
    apply(a, |b: Arena| -> Int { with b { let x = rc[b.alloc](5); destroy x; }; with io = WorkStealing { io.readable() }; 1 })
}
fn made[al: Alloc]() -> Int {
    make[al](|b: Arena| -> Int { with b { let x = rc[b.alloc](5); destroy x; }; with io = WorkStealing { io.readable() }; 2 })
}
fn before[al: Alloc]() -> Int {
    with io = WorkStealing { io.readable() };
    with p = P(1, 0) {
        with t = Tr[al] {
            let a = arena[t]();
            apply(a, |b: Arena| -> Int { with b { let x = rc[b.alloc](5); destroy x; }; 3 })
        }
    }
}
fn local[al: Alloc]() -> Int {
    with p = P(1, 0) {
        with t = Tr[al] {
            let a = arena[t]();
            apply(a, |b: Arena| -> Int { with b { let x = rc[b.alloc](5); destroy x; }; with io = LocalExecutor { io.readable() }; 4 })
        }
    }
}
fn main[al: Alloc]() -> Int { portable[al]() +% made[al]() +% before[al]() +% local[al]() }
