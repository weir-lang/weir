// corpus.md §5.F A-migrate-call-frame-shared ✅ R-migrate-call-frame-backing's neighbour: the recursive call's frame comes from a `shared` stateless allocator
// The callee returns on another thread and gives its chunk back through `p.free` there, which a portable token may (R-Migrate clause 2; decision 6600).
handler Pass[up: Alloc] for Alloc shared region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn rec[io: Io, al: Alloc portable](n: Int) -> Unit { if n > 0 { rec[io, al](n -% 1); io.readable() } else { io.readable() } }
fn main[al: Alloc]() -> Int {
    with p = Pass[al] { with io = WorkStealing { rec[io, p](2) } };
    0
}
