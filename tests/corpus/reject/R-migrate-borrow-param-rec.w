// corpus.md §5.O.5 R-migrate-borrow-param-rec ❌ R-Migrate

// As R-migrate-borrow-param-referent with `fn wait[io: Io](r: &Int, n: Int) -> Int { if n == 0 { io.readable(); *r } else { wait[io](r, n - 1) } }`: the recursive call first sees the optimistic summary, and the worklist fixpoint (decision 64) reaches `holds_params = {r}`. Migration monitor.
//~ ERROR R-Migrate @11
//~ UNCHECKED violation migration
struct A: forget affine { v: Int }
fn wait[io: Io, al: Alloc](r: &Int, n: Int) -> Int { if n == 0 { io.readable(); *r } else { wait[io, al](r, n -% 1) } }
fn main[al: Alloc]() -> Int {
    with io = WorkStealing {
        let a = A { v: 1 };
        wait[io, al](&a.v, 2)
    }
}
