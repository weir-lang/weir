// Replaces tests/native.rs `generic_handlers_throw_and_arena_boxes_differential`.
effect Ord<T> { tail op cmp(a: &T, b: &T) -> Int; }
effect Id<T> { tail op id(x: T) -> T; }
handler IntOrd for Ord<Int> { tail cmp(a: &Int, b: &Int) { *a -% *b } }
handler HId<T: copy>(tag: Str) for Id<T> {
    tail id(x: T) { event(self.tag); x }
}
fn max<T: copy>[o: Ord<T>](a: T, b: T) -> T {
    if o.cmp(&a, &b) >= 0 { a } else { b }
}
fn main() -> Int {
    with o = IntOrd {
        with i = HId<Int>("id_int") {
            with s = HId<Str>("id_str") {
                let _ = s.id("hello");
                max<Int>[o](i.id(10), i.id(25))
            }
        }
    }
}

//> outcome: value 25
//> trace: id_str, id_int, id_int
