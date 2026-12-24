// corpus.md §5.O.5 R-held-owner-partial-migrate ❌ R-Migrate: a struct with only its arena field set: its scope's end releases that field, on the thread the task moved to
// The check asked only a local initialised whole what its end releases (decision 15985). Migration monitor.
//~ ERROR R-Migrate @16
//~ UNCHECKED violation migration
struct Q: forget copy { x: Int }
struct Op: forget { a: Arena, n: Int }
handler Up[up: Alloc](n: Int) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn mk[b: Alloc]() -> Arena { let a = arena[b](); let r = alloc_ref(a, Q { x: 1 }); a }
fn main[al: Alloc]() -> Int { with mv = WorkStealing { with b = Up[al](0) {
    let u: Op = uninit;
    u.a = mk[b]();
    shield { mv.readable() };
    1
} } }
