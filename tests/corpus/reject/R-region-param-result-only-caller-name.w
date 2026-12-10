// corpus.md §5.D.1 R-region-param-result-only-caller-name ❌ W-Type: a result-only region parameter `r` that nothing fixes is the caller's ambient region, never the caller's own region spelled `r` (decision 10800)
// Before decision 10800 `none()` in `g` was typed `Option<Box[r] Int>` in `none`'s spelling, which `g` read as its own `r`, so the arms agreed and the program checked. Now `o` is in `g`'s `_`, and the arms disagree.
//~ ERROR W-Type @6
//~ ERROR W-Type @8
fn none<r: region>() -> Option<Box[r] Int> { None<Box[r] Int>() }
fn g<r: region>[a: Alloc[r]]() -> Box[r] Int {
    let o = none();
    match o { Some(b) => b, None => new[a] (5) }
}
fn main[al: Alloc]() -> Int {
    let s = arena[al]();
    let n = with s { let b = g[s.alloc](); let k = *b; destroy b; k };
    n
}
//| fn g<r>() -> Box<Int> in r with Alloc in r { let o = none(); match o { Some(b) => b, None => Box::new(5) } }
