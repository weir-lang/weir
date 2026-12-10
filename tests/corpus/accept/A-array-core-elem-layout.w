// corpus.md §5.W.25 A-array-core-elem-layout ✅ R-Array: an array's elements take their type's layout (`Index::layout`) wherever the array is made, so `rc` of an array asks the payload's size `n * size(T)`: (19, 8) for three `Atomic[u8]`, (48, 8) for two `Mutex[Int]`, (18, 8) for one `Atomic[u16]`
// The allocator notes each request as `size * 1000 + align`, six digits apiece. The run reads each literal's element type from the check (`Literals::elems`); it used to guess it from the first element's value, which takes an atomic or a mutex for a word: (40, 8), (32, 8), (24, 8).
//~ OUTCOME value 19008048008018008
effect Log { tail op note(n: Int) -> Unit; tail op total() -> Int; }
handler Acc(mut acc: Int) for Log {
    tail note(n: Int) { self.acc = self.acc *% 1000000 +% n }
    tail total() { self.acc }
}
handler Sz[up: Alloc, g: Log] for Alloc region up {
    tail alloc(l: Layout) {
        g.note(wrap<usize, Int>(l.size) *% 1000 +% wrap<usize, Int>(l.align));
        up.alloc(l)
    }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn main[a: Alloc]() -> Int {
    with g = Acc(0) {
        with c = Sz[a, g] {
            let r = rc[c]([atomic<u8>(1u8), atomic<u8>(2u8), atomic<u8>(3u8)]);
            destroy r;
            let m = rc[c]([mutex<Int>(1), mutex<Int>(2)]);
            destroy m;
            let u = rc[c]([atomic<u16>(1u16)]);
            destroy u;
        };
        g.total()
    }
}
