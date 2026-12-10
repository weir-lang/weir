// corpus.md §5.D.1 A-identity-one-owner-main-read ✅ a handler with one pool field answers `Mk<Gen[_] N>` with a handle a clause made in it, read in the `with` body, for a pool moved in from a local and for a new one
// Native code once read such a handle at the moved pool's old local, halting "stale pool handle" where `weir run` gives the node (spikes/r13000-home/open/one-owner-main-read.w): a `with` body now finds a pool moved into the state in the frame. Value 6.
//~ OUTCOME value 6
struct N: forget copy { v: Int }
effect Mk<T> { tail op mk(v: Int) -> T; }
handler K(a: Pool[N]) for Mk<Gen[_] N> {
    tail mk(v: Int) { gen_new(self.a, N { v: v }) }
    finally { let m = self.a; destroy m }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let n = with k = K(p) { let g = k.mk(3); gen_get[pn](g).v };
    n +% with k = K(pool[al]()) { let g = k.mk(3); gen_get[pn](g).v }
}
