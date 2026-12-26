// An array at the length limit (2^20 elements, 1 MiB) is built by `array_repeat`, held in a struct
// passed and returned by value, written and read at its last element.
// Replaces tests/native/arrays.rs `array_at_max_by_value_differential`.
struct Holder: forget { tag: Int, on: Array[1048576] Bool }
fn make(t: Int) -> Holder { Holder { tag: t, on: array_repeat(false, 1048576usize) } }
fn flip[p: Panic](h: Holder) -> Holder {
    let g = h;
    let _ = array_replace[p](&mut g.on, 1048575usize, true);
    g
}
fn main[p: Panic]() -> Int {
    let h = flip[p](make(7));
    if array_get[p](&h.on, 1048575usize) { h.tag } else { 0 }
}

//> outcome: value 7
//> trace:
