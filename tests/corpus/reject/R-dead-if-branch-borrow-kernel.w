// corpus.md §5.K.68 R-dead-if-branch-borrow-kernel ❌ W-Type: after a `panic` in a condition, `z` is an `if` of two blocks on a dead path, so `&z` is an `&!` where `get` takes an `&Int`
// Weir and the model type a block on a dead path `!` alike since `weir kernel` exports a lone-tail block as a `;` chain (decision 746); before, the model typed `z` `Int` and accepted. Static only.
//~ ERROR W-Type @9
fn get(a: &Int) -> Int { *a }
fn main[p: Panic]() -> Int {
    let x = 1;
    let y = if p.panic("stop") > x { 1 } else { 2 };
    let z = if coin() { 0 } else { 0 };
    get(&z)
}
