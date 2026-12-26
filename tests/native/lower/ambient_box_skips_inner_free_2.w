// Destroying a `Box[_]` frees it through the `Free` serving the ambient region, never through an
// inner `Free` handler serving a region of its own (both opt levels match the interpreter).
// Replaces tests/native.rs `ambient_box_skips_inner_free_differential`.
struct R: destruct { n: Int }
effect Mk { tail op mk() -> Box[_] R; }
handler H[al: Alloc] for Mk { tail mk() { new[al] R { n: 3 } } }
handler Leak for Free { tail free(p: Mem[_]) { discard p; event("leak") } }
fn go[fr: Free, e: Mk]() -> Int {
    let b = e.mk();
    let n = b.n;
    with f = Leak { destroy b };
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

//> outcome: value 3
//> trace:
