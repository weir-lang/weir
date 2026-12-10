// corpus.md §5.K.14 R-raise-clause-store-deps ❌ R-Escape, R-Escape

// A `raise` clause storing `self.r` through `&mut dst` is R-Escape at the clause, and the perform site still records the store: `slot` borrows `x`, moved before `*slot` (object-liveness). (kills `src/check/handlers.rs:674:16: delete ! in Checker<'p>::clause_precheck`) A `raise` clause that stores `self.r` through its `&mut` parameter is R-Escape (the perform site's frame is gone), and the perform site still records the store: `slot` then borrows `x`, which is moved before `*slot`.
//~ ERROR R-Escape @8
//~ ERROR R-Escape @16
//~ UNCHECKED violation object-liveness
effect Put { raise op put(dst: &mut &Int) -> !; }
handler O(r: &Int) for Put { raise put(dst: &mut &Int) { *dst = self.r; () } }
struct S: forget { v: Int }
fn main() -> Int {
    let x = S { v: 1 };
    let y = 2;
    let slot = &y;
    with o = O(&x.v) { o.put(&mut slot) };
    let q = x;
    *slot
}
//| effect Put { raise op put(dst: &mut &Int) -> !; }
//| handler O(r: &Int) for Put { raise put(dst: &mut &Int) { *dst = self.r; () } }
//| struct S: forget { v: Int }
//| fn main() -> Int {
//|     let x = S { v: 1 };
//|     let y = 2;
//|     let slot = &y;
//|     with o = O(&x.v) { o.put(&mut slot) };
//|     let q = x;
//|     *slot
//| }
