// corpus.md §5.K.207 R-init-two-aborts-of-which-one-set-it ❌ R-Init: of two aborts to one `with` whose body never ends, one leaves `x` set and the other does not
// Past the `with` only what every abort to it set is set (R-Edge clause 6, R-Init clause 3).
//~ ERROR R-Init @10
//~ UNCHECKED ill-formed
handler C for Throw { raise throw(m: Str) { () } }
fn main() -> Int {
    let x: Int = uninit;
    with t = C {
        if false { x = 1; t.throw("e") } else { t.throw("e") } };
    x
}
