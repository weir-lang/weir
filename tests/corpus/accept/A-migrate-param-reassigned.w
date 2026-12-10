// corpus.md §5.K.15 A-migrate-param-reassigned ✅ `wait` sets `r = s` and holds only `&r` across `io.readable()`, so only `s`'s referent is held

// argument 1 may borrow an `affine` struct (holds_params covers referents, not the parameter local). (kills `src/check/driver.rs:861:32: replace + with * in Checker<'p>::check_fn_body`) As R-migrate-borrow-param-referent, but `wait` points `r` at `s`'s referent before the migration: only argument 2 is held, so argument 1 may borrow an `affine` struct.
//~ OUTCOME value 2
struct A: forget affine { v: Int }
fn wait[io: Io](r: &Int, s: &Int) -> Int {
    r = s;
    let rr = &r;
    io.readable();
    **rr
}
fn main() -> Int {
    with io = WorkStealing {
        let a = A { v: 1 };
        let b = 2;
        wait[io](&a.v, &b)
    }
}
//| fn wait[io: Io](r: &Int, s: &Int) -> Int { r = s; let rr = &r; io.readable(); **rr }
