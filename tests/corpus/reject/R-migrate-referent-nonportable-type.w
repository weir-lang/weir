// corpus.md §5.K.15 R-migrate-referent-nonportable-type ❌ R-Migrate

// As R-migrate-borrow-param-referent with `r: &A` and only `&r.v` held: a parameter's referent counts as portable in the callee and is checked at the call site through `holds_params`, so only the call line is reported; unchecked, migration. (kills `src/check/edges.rs:809:18: replace match guard l.kind == LocalKind::Referent with false in Checker<'p>::shallow_portable`)
//~ ERROR R-Migrate @11
//~ UNCHECKED violation migration
struct A: forget affine { v: Int }
fn wait[io: Io](r: &A) -> Int { let y = &r.v; io.readable(); *y }
fn main() -> Int {
    with io = WorkStealing {
        let a = A { v: 1 };
        wait[io](&a)
    }
}
//| fn wait[io: Io](r: &A) -> Int { let y = &r.v; io.readable(); *y }
