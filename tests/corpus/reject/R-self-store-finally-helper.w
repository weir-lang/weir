// corpus.md §5.L.4 R-self-store-finally-helper ❌ R-Store: `finally` hands `self.h` and a borrow of its own box to a helper that stores the borrow into what `self.h` points to
// `set` stores `&b.v` into `hold`, which outlives the `with`; `finally` then destroys `b`, and `main` reads `*hold.r` out of the freed box. The store lands in `*self`, what the handler's fields borrow, which outlives `finally` (R-Store clause 6, decision 664); before, `*self` had no type, so the call's write-back skipped it. Object-liveness monitor.
//~ ERROR R-Store @11
//~ UNCHECKED violation object-liveness
struct Holder: forget { r: &Int }
struct Q: destruct { v: Int }
fn set(h: &mut Holder, x: &Int) -> Unit { h.r = x }
effect Stash { tail op stash() -> Unit; }
handler H[Alloc: Alloc, Free: Free](h: &mut Holder) for Stash {
    tail stash() {}
    finally { let b = new[Alloc] Q { v: 5 }; set(self.h, &b.v); destroy b; }
}
fn main[Alloc: Alloc, Free: Free]() -> Int {
    let zero = 0;
    let hold = Holder { r: &zero };
    with h = H[Alloc, Free](&mut hold) { h.stash() };
    let c = new[Alloc] Q { v: 77 };
    let out = *hold.r;
    destroy c;
    out
}
//| struct Holder { r: &Int }
//| struct Q { v: Int }
//| fn set(h: &mut Holder, x: &Int) { h.r = x }
//| effect Stash { fn stash() -> Unit; }
//| handler H(h: &mut Holder) for Stash with Alloc, Free {
//|     fn stash() { }
//|     finally { let b = new Q { v: 5 }; set(self.h, &b.v) }
//| }
//| fn main() -> Int with Alloc, Free {
//|     let zero = 0;
//|     let hold = Holder { r: &zero };
//|     with H(&mut hold) { stash() };
//|     let c = new Q { v: 77 };
//|     let out = *hold.r;
//|     out
//| }
