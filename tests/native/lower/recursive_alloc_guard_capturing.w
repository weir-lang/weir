// Replaces tests/native.rs `RECURSIVE_ALLOC_GUARD_CAPTURING`.
struct P: forget { x: Int }
fn guard[al: Alloc, fr: Free](f: fn[a: Alloc, r: Free]() -> Int, n: Int) -> Int {
    let v = f[al, fr]();
    if n > 0 {
        let g = fn[a: Alloc, r: Free] || -> Int {
            let b = new[a] P { x: n };
            let y = b.x;
            destroy[r] b;
            y +% f[a, r]()
        };
        v +% guard[al, fr](g, n -% 1)
    } else { v }
}
fn main[al: Alloc, fr: Free]() -> Int { guard[al, fr](fn[a: Alloc, r: Free] || -> Int { 1 }, 2) }

//> outcome: value 8
//> trace:
