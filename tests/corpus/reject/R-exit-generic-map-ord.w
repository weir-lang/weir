// corpus.md §5.N R-exit-generic-map-ord ❌ R-TypeBound, W-Cap
// Nearest reject to `A-exit-generic-map-ord`: instantiating `map_clamp<T: copy>` at a non-`copy` type `File` violates `T: copy` (R-TypeBound), and supplying an `Ord<Str>` capability where `Ord<Int>` is expected is rejected by W-Cap.
//~ ERROR R-TypeBound @17
//~ ERROR W-Cap @20
effect Ord<T> { tail op cmp(a: &T, b: &T) -> Int; }
handler IntOrd for Ord<Int> { tail cmp(a: &Int, b: &Int) { *a -% *b } }
handler StrOrd for Ord<Str> { tail cmp(a: &Str, b: &Str) { 0 } }
struct File: destruct { fd: Int } drop { () }
handler FileOrd for Ord<File> { tail cmp(a: &File, b: &File) { a.fd -% b.fd } }

fn clamp<T: copy>[o: Ord<T>](x: T, lo: T) -> T {
    if o.cmp(&x, &lo) < 0 { lo } else { x }
}

fn main() -> Int {
    with fo = FileOrd {
        let f = clamp<File>[fo](File { fd: 1 }, File { fd: 2 });
        destroy f
    };
    with so = StrOrd { clamp<Int>[so](1, 2) }
}
//| clamp::<File>(File { fd: 1 }, File { fd: 2 })            // ERROR R-TypeBound: `File` is not `Copy`
