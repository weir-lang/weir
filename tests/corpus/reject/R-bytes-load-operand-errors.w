// corpus.md §5.Z.2 R-bytes-load-operand-errors ❌ W-TypeArity, W-Name
// A word load names its `T`: without it the call is W-TypeArity and nothing else. An operand already reported (an unknown name, W-Name) gives the call no more errors, so the proved form owes no entry fact for a window it cannot state (decision 3899).
//~ ERROR W-TypeArity @9
//~ ERROR W-Name @10
//~ ERROR W-Name @11
//~ UNCHECKED ill-formed
fn main[p: Panic]() -> Int {
    let b: Array[8] u8 = array_repeat(0u8, 8);
    let x = load_be[p](array_view(&b), 0);
    let y = load_be<u64>(array_view(&b), nope);
    store_le(array_view_mut(&mut b), gone, 1u16);
    0
}
