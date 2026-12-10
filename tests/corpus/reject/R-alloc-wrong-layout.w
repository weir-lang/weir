// corpus.md §5.W.2 R-alloc-wrong-layout ❌ R-UnsafeScope: a delegating `alloc` asks its backing for a smaller block than it was asked for; only `unsafe` code makes a `Layout`

// When `Layout` was a `copy` struct safe code could build, this clause handed back a 1-byte block for a 16-byte request, which the placement of `S` overran (`raw`), and freed with a layout of its own choosing. A `Layout` is the request a clause is handed: safe code forwards it or aborts (decision 653). Unchecked, the 1-byte block does not fit the 16-byte request where it becomes storage, which halts (decision 668).
//~ ERROR R-UnsafeScope @8
//~ UNCHECKED outcome
struct S: forget { x: Int, y: Int }
handler Small[up: Alloc] for Alloc region up {
    fallible alloc(l: Layout) { up.alloc(Layout { size: 1usize, align: 1usize }) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn main[alloc: Alloc]() -> Int {
    with a = Small[alloc] {
        let b = new[a] S { x: 1, y: 2 };
        let v = b.x;
        destroy b;
        v
    }
}
