// corpus.md §5.K.33 R-region-name-param-sort ❌ W-Name: a written type's region names a `<r: region>` binder of that name: not a type parameter, nor another region parameter
// (kills `check_regions_named`'s `tp.bound.sort == ParamSort::Region && tp.name == r` mutants: `||` or `!=` there binds `q` through `r`, `!=` on the sort binds `T`; decision 488) Each signature names one unbound region, on its own line.
//~ ERROR W-Name @6
//~ ERROR W-Name @7
struct N: forget { x: Int }
fn keep<T: copy>(b: Box[T] N) -> Box[T] N { b }
fn other<r: region>(b: Box[q] N) -> Box[q] N { b }
fn main() -> Int { 0 }
