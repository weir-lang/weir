// corpus.md §5.O.5 R-migrate-self-borrow-finally ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// A `finally` reads `*self.r` after it suspends under `WorkStealing`, which may migrate the task; the `with` installs `G(&a.v)` with `a` affine, so the state's borrow moves with the task (R-Migrate clause 1, decision 317). `G`'s published facts say its `finally` holds what the fields borrow across a migration (`self_held`); the `with` checks that storage as a call checks a callee's borrow parameter: R-Migrate. Vehicle (round r13000): the suspension was in a same-thread `Nursery` child the `finally` spawned (found by the mutation fuzzer on R-spawn-self-borrow-finally).
//~ ERROR R-Migrate @24
//~ UNCHECKED violation migration
struct A: forget affine {
    v: Int,
}

effect X {
    tail op x() -> Unit;
}

handler G[mv: Io](r: &Int) for X shared {
    tail x() { () }
    finally {
        shield { mv.readable() };
        let v = *self.r;
        ()
    }
}

fn main() -> Unit { with mv = WorkStealing {
    let a = A { v: 1 };
    with g = G[mv](&a.v) { () }
} }
