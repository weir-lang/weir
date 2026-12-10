// corpus.md §5.D R-unbox-dyn ❌ W-Type

// A `dyn` box holds a closure environment of no type a program can name, so it has no payload to answer: `unbox` takes a `Box[r] T` (W-Type).
//~ ERROR W-Type @8
//~ UNCHECKED ill-formed
fn main[al: Alloc]() -> Int {
    let f = dyn[al] |x: Int| -> Int { x };
    let g = unbox(f);
    1
}
