// corpus.md §5.S.2 R-type-frozen-mut-write ❌ W-Type `**r = 5` with `r: &&mut Int`: an `&mut` reached through `&` is frozen

// Storage behind `&T` is read-only whatever `&mut`s the path crosses after it (W-Type clause 15, decision 644). Accepted before.
//~ ERROR W-Type @5
fn w(r: &&mut Int) -> Unit { **r = 5; }
fn main() -> Int { let x = 1; let m = &mut x; w(&m); x }
