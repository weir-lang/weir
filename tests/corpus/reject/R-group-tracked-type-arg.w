// corpus.md §5.R.9 R-group-tracked-type-arg ❌ W-Type: an owner type's release list names `Group`, a type argument

// R-Held clause 11: `Group` is never a type argument (`check_ty_wf_walk`'s owner arm: an owner's arguments are not `Ty::args`). Unchecked, nothing uses it: the program returns 0.
//~ ERROR W-Type @6
//~ UNCHECKED outcome
fn f(o: &Tracked[Group]) -> Int { 0 }
fn main() -> Int { 0 }
