// corpus.md §5.O.5 R-migrate-loop-first-param-referent ❌ R-Migrate

// As R-migrate-borrow-param-referent where `spin`, the program's first function, reads `*r` first in a `loop` whose body then migrates. The back edge keeps `r` live across `io.readable()`, so `spin` holds its referent across the migration (`holds_params`) and the call is R-Migrate. Liveness numbers the program's code from position 0, and a loop body's live range began one past the position before it, clamped at 0: the first function's loop lost its first position, the next iteration's read, and the run read the `affine` `A` on the thread it moved to (migration monitor). Its interface hung on which function was numbered first (decision 12170).
//~ ERROR R-Migrate @18
//~ UNCHECKED violation migration
struct A: forget affine { v: Int }
fn spin[io: Io](r: &Int, n: Int) -> Int {
    loop {
        let v = *r;
        if n > 0 { return v } else { () };
        io.readable();
        n = n +% 1;
    }
}
fn main() -> Int {
    with io = WorkStealing {
        let a = A { v: 1 };
        spin[io](&a.v, 0)
    }
}
