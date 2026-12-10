// corpus.md §5.K.15 A-migrate-closure-param-reassigned ✅ As A-migrate-param-reassigned with a closure `|r: &Int, s: &Int|`

// its `holds_params` names held referents, not the parameter local itself. (kills `src/check/calls.rs:498:34: replace + with * in Checker<'p>::check_closure`)
//~ OUTCOME value 2
struct A: forget affine { v: Int }
fn main() -> Int {
    with io = WorkStealing {
        let a = A { v: 1 };
        let b = 2;
        let f = |r: &Int, s: &Int| -> Int {
            r = s;
            let rr = &r;
            io.readable();
            **rr
        };
        f(&a.v, &b)
    }
}
