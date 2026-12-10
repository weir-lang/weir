// corpus.md §5.S.2 R-frozen-rc-held-mut-reborrow ❌ W-Type: a shared reborrow `s = &*(*q).r` through the `&mut n` an `Rc`'s payload holds, read after a write through the same `&mut`; unchecked, frozen-referent fires at the read
// W-Type rejects `*(*q).r = 5` (an `&mut` reached through a handle is read-only there, W-Type clause 15), the one report: R-Loan's report at `*s`, through the write past the handle ending `s`'s loan of `n`, was deleted with that route (decision 7770). Unchecked, `s`'s walk left the `Rc`'s payload, handle storage, through an `&mut` made outside a handle, so it is a borrow of no handle's storage and takes the run's stamp (`Zone::through`, `Freeze::Open`), and `*s` meets `n` written since (decision 7105; it ran to `value 5` before, decision 7202). The same through a struct field or a box fired already.
//~ ERROR W-Type @10
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let q = rc[al](S2 { r: &mut n });
    let s = &*(*q).r;
    *(*q).r = 5;
    let x = *s;
    destroy q;
    x
}
