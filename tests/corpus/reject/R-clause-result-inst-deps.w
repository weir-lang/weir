// corpus.md §5.K.14 R-clause-result-inst-deps ❌ R-Escape

// A `raise` clause's value `up.get()` borrows what `O`'s field borrows, so the `with` value `p` depends on `x`; moving `x` before `*p` is R-Escape (object-liveness). (kills `src/check/handlers.rs:521:13: delete field results from struct CapInfo expression in Checker<'p>::handler_local_ctx`, `src/check/handlers.rs:647:16: delete ! in Checker<'p>::check_clauses`, `src/check/handlers.rs:648:31: replace |= with &= in Checker<'p>::check_clauses`) `I`'s `raise` clause returns `up.get()`, which borrows what `O`'s field borrows (`x`): the value of `I`'s `with` depends on `x`, so moving `x` before reading `*p` is R-Escape.
//~ ERROR R-Escape @16
//~ UNCHECKED violation object-liveness
effect Get { tail op get() -> &Int; }
handler O(r: &Int) for Get { tail get() { self.r } }
effect Fetch { raise op fetch() -> !; }
handler I[up: Get] for Fetch { raise fetch() { up.get() } }
struct S: forget { v: Int }
fn main() -> Int {
    let x = S { v: 1 };
    with o = O(&x.v) {
        let p = with i = I[o] { i.fetch() };
        let q = x;
        *p
    }
}
//| effect Get { tail op get() -> &Int; }
//| handler O(r: &Int) for Get { tail get() { self.r } }
//| effect Fetch { raise op fetch() -> !; }
//| handler I[up: Get] for Fetch { raise fetch() { up.get() } }
//| struct S: forget { v: Int }
//| fn main() -> Int {
//|     let x = S { v: 1 };
//|     with o = O(&x.v) {
//|         let p = with i = I[o] { i.fetch() };
//|         let q = x;
//|         *p
//|     }
//| }
