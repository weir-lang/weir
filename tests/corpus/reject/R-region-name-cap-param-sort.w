// corpus.md §5.K.33 R-region-name-cap-param-sort ❌ W-Name, R-UnusedCap: the region a `Free[…]` capability parameter serves names a `<r: region>` binder of that name: not a type parameter, nor another region parameter
// (kills `check_cap_params_wf`'s `tp.bound.sort == ParamSort::Region && tp.name == *r` mutants; decision 488) Each signature names one unbound region, on its own line.
//~ ERROR R-UnusedCap @7
//~ ERROR R-UnusedCap @8
//~ ERROR W-Name @7
//~ ERROR W-Name @8
fn freeit<T: copy>[f: Free[T]]() -> Int { 0 }
fn other<r: region>[f: Free[q]]() -> Int { 0 }
fn main() -> Int { 0 }
