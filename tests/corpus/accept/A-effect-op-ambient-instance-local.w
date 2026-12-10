// corpus.md §5.D.1 A-effect-op-ambient-instance-local ✅ R-Home
// An instance installed inside `with frame` with `frame`'s allocator has `frame` for its `_`: `go[frame.free, e]()` fixes `go`'s `_` to `frame` consistently with `e`, and `destroy b` frees the box there (decision 377; value 3).
//~ OUTCOME value 3
struct R: destruct { n: Int }
effect Mk { tail op mk() -> Box[_] R; }
handler H[al: Alloc] for Mk { tail mk() { new[al] R { n: 3 } } }
fn go[fr: Free, e: Mk]() -> Int {
    let b = e.mk();
    let n = b.n;
    destroy b;
    n
}
fn main[al: Alloc]() -> Int {
    let frame = arena[al]();
    let v = with frame {
        with e = H[frame.alloc] { go[frame.free, e]() }
    };
    destroy frame;
    v
}
