// corpus.md §5.K.14 R-region-name-serving-cap ❌ W-Name

// A capability that serves a region but owns none names no region: `Box[alloc]` is W-Name (write `Box[_]`); decision 99.
//~ ERROR W-Name @7
struct N: forget { x: Int }
fn main[alloc: Alloc]() -> Int {
    let b: Box[alloc] N = new[alloc] N { x: 1 };
    let n = b.x;
    destroy b;
    n
}
//| struct N: forget { x: Int }
//| fn main[alloc: Alloc, fr: Free]() -> Int {
//|     let b: Box[alloc] N = new[alloc] N { x: 1 };
//|     let n = b.x;
//|     destroy b;
//|     n
//| }
