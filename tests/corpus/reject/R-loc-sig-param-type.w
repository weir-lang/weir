// corpus.md §5.L.13 R-loc-sig-param-type ❌ W-Type

// An ill-formed parameter type is reported at the type. An ill-formed parameter type is reported at the type, on its own line.
//~ ERROR W-Type @7
struct P: forget { x: Int }
fn f(
    p: P[_]
) -> Int { 0 }
fn main() -> Int { 0 }
