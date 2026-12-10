// corpus.md §5.D.1 R-name-region-cap-effect-arg ❌ W-Name: a capability parameter's effect arguments name only region binders a call instantiates
// `g: Get<Ref[zz] Int>` names a region that is neither the unit's region parameter nor reserved (core.md W-Name clause 2). Before decision 695 a capability parameter's effect arguments were never checked for regions.
//~ ERROR W-Name @5
effect Get<T> { tail op get() -> Int; }
fn f[g: Get<Ref[zz] Int>]() -> Int { g.get() }
fn main() -> Int { 1 }
