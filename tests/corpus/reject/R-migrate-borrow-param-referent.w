// corpus.md §5.O.5 R-migrate-borrow-param-referent ❌ R-Migrate

// The same (as R-migrate-state-borrow) through a callee: `fn wait[io: Io](r: &Int) -> Int { io.readable(); *r }` called as `wait[io](&a.v)` with `a: A` affine. The callee cannot see its parameter's referent; its summary now says which parameters' referents it holds across a migration point (`InstSummary::holds_params`), and the call checks what those arguments reach (`held_args_check`). Migration monitor.
//~ ERROR R-Migrate @11
//~ UNCHECKED violation migration
struct A: forget affine { v: Int }
fn wait[io: Io](r: &Int) -> Int { io.readable(); *r }
fn main() -> Int {
    with io = WorkStealing {
        let a = A { v: 1 };
        wait[io](&a.v)
    }
}
