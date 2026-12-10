// corpus.md §5.L.3 R-span-cap-field ❌ W-Name, R-Canonical, R-UnusedCap

// An unknown field, an unknown capability argument and a canonical guard without a consumer are reported at their own lines, not at the enclosing expression's; the surplus field is not also W-Arity (decision 98).
//~ ERROR R-Canonical @22
//~ ERROR R-UnusedCap @12
//~ ERROR R-UnusedCap @13
//~ ERROR W-Name @16
//~ ERROR W-Name @20
//~ UNCHECKED ill-formed
struct P: forget { x: Int }
struct T: linear { n: Int }
fn f[t: Throw](n: Int) -> Int { n }
fn main[t: Throw]() -> Int {
    let p = P {
        x: 1,
        y: 2
    };
    let k = T { n: 1 };
    let n = f[
        nosuch
    ](p.x) on_abort
        k;
    discard k;
    n
}
