// corpus.md §5.L.15 R-fn-param-region-cap ❌ W-Name, W-Type

// A signature names regions by owner; an allocator capability parameter owns none, and the caller's `Box[_]` is not `Box[a]`.
//~ ERROR W-Name @7
//~ ERROR W-Type @10
struct N: forget { x: Int }
fn get(b: &Box[a] N) -> Int { b.x }
fn main[alloc: Alloc, fr: Free]() -> Int {
    let b = new[alloc] N { x: 1 };
    let n = get(&b);
    destroy b;
    n
}
//| fn get[a: Alloc](b: &Box[a] N) -> Int { b.x }
