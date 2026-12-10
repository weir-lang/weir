// corpus.md §5.D.1 R-name-region-clause-param ❌ W-Name, W-Type: a clause parameter's type is written in the handler and names only its binders
// The clause's `Ref[zz] Int` names a region nothing binds where the clause is written: W-Name (core.md W-Name clause 2), besides the W-Type against the op's `Ref[_] Int`. Before decision 695 a clause parameter's type was resolved without the W-Name check (W-Type alone).
//~ ERROR W-Name @6
//~ ERROR W-Type @6
effect Get { tail op get(x: Ref[_] Int) -> Int; }
handler H for Get { tail get(x: Ref[zz] Int) { 1 } }
fn main() -> Int { 1 }
