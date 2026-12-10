// corpus.md §5.O.5 R-migrate-borrow-param-chain ❌ R-Migrate

// As R-migrate-borrow-param-referent through `fn mid[io: Io](r: &Int) -> Int { wait[io](r) }`: the check at `mid`'s call of `wait` records `mid`'s own referent as held, so `mid`'s summary holds it too. Migration monitor. As R-migrate-borrow-param-referent through `mid`, which passes its own parameter on: `wait`'s summary makes `mid`'s referent held too.
//~ ERROR R-Migrate @12
//~ UNCHECKED violation migration
struct A: forget affine { v: Int }
fn wait[io: Io](r: &Int) -> Int { io.readable(); *r }
fn mid[io: Io](r: &Int) -> Int { wait[io](r) }
fn main() -> Int {
    with io = WorkStealing {
        let a = A { v: 1 };
        mid[io](&a.v)
    }
}
