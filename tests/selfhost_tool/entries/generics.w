effect Ord<T> { tail op cmp(a: &T, b: &T) -> Int; }
struct P: forget { x: Int }
pub fn min_val<T: copy>[o: Ord<T>](a: T, b: T) -> T { if o.cmp(&a, &b) <= 0 { a } else { b } }
pub fn first(a: &Int, b: &Int) -> &{a} Int { a }
pub fn box_in<r: region>[a: Alloc[r]](v: Int) -> Box[r] P { new[a] P { x: v } }
fn main() -> Int { 0 }
