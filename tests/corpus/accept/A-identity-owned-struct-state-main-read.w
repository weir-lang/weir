// corpus.md §5.D.1 A-identity-owned-struct-state-main-read ✅ a handler whose state is an owned struct holding a pool answers `Mk<Gen[_] N>` with a handle a clause made in it, read in the `with` body
// Decision 13018 (the review's H2): native code read the handle at the struct literal's pool, which had moved into the frame, and halted "stale pool handle" where `weir run` gives value 3; a `with` body now finds the owners a state field's owned struct holds in the frame, as it finds a pool field.
//~ OUTCOME value 3
struct N: forget copy { v: Int }
effect Mk<T> { tail op mk(v: Int) -> T; }
struct S: destruct { q: Pool[home; N] }
handler K(s: S) for Mk<Gen[_] N> {
    tail mk(v: Int) { gen_new(self.s.q, N { v: v }) }
    finally { let t = self.s; destroy t }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    with k = K(S { q: pool[al]() }) { let g = k.mk(3); gen_get[pn](g).v }
}
