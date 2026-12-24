// corpus.md §5.K.4 A-held-owner-canonical-guard ✅ R-Canonical: `on_abort t` moves `t`, which holds an arena, into its consumer, as the call it stands for does
// Native code passed the place and left it to the scope's end, which released the arena again: a double free (decision 15985). Two guards run on one abort, the inner first, and one of a `Mutex` is the same.
//~ OUTCOME value 7
//~ TRACE shut, free, close, free
struct Q: forget copy { x: Int }
effect Ex { raise op boom() -> !; }
handler Catch for Ex { raise boom() { 7 } }
handler Bk[up: Alloc](n: Str) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { event(self.n); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn mk[b: Alloc]() -> Arena { let a = arena[b](); let r = alloc_ref(a, Q { x: 1 }); a }
#[on_abort = close]
struct Tx: linear { a: Arena, n: Int }
fn close(t: Tx) -> Unit { match t { Tx(a, n) => event("close") } }
#[on_abort = shut]
struct Lk: linear { m: Mutex[Arena], n: Int }
fn shut(l: Lk) -> Unit { match l { Lk(m, n) => event("shut") } }
fn step[c: Ex]() -> Int { if coin() { 1 } else { c.boom() } }
fn main[al: Alloc]() -> Int { with u = Bk[al]("free") { with c = Catch {
    let t = Tx { a: mk[u](), n: 2 };
    let l = Lk { m: mutex(mk[u]()), n: 2 };
    let i = (step[c]() on_abort l) on_abort t;
    shut(l);
    close(t);
    i
} } }
