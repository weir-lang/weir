// corpus.md §5.K.50 R-glue-by-value-params ❌ R-DropRow: a generic struct's glue destroys the `T` its fields hold by value inside an `Option`, a `Mutex` or a tracked owner's list with its own capabilities, which must destroy the argument
// (kills `src/check/drops.rs:1366:9: delete match arm Ty::Named(_, _, args) in by_value_params`, `src/check/drops.rs:1367:9: delete match arm Ty::Boxed(_, i) | Ty::Rc(_, i) | Ty::Mutex(i) in by_value_params`, `src/check/drops.rs:1368:9: delete match arm Ty::Owner(_, ts) in by_value_params`) `D`'s glue needs `Lg`, which each `W`'s glue does not take; `lg` is in scope at each `destroy`, so only `glue_instance`'s check reports it. Unchecked, `D`'s glue runs with no `Lg` (ambient monitor).
//~ ERROR R-DropRow @17
//~ ERROR R-DropRow @19
//~ ERROR R-DropRow @21
//~ UNCHECKED violation ambient
effect Fs { tail op close(x: Int) -> Unit; }
effect Lg { tail op log(m: Str) -> Unit; }
handler FsLog for Fs { tail close(x: Int) { event("close") } }
handler HLg for Lg { tail log(m: Str) { event(m) } }
struct D: destruct { x: Int } drop[lg: Lg] { lg.log("d") }
struct W1<T>: destruct { v: Option<T> } drop[fs: Fs] { let v = self.v; destroy[fs] v }
struct W2<T>: destruct { v: Mutex[T] } drop[fs: Fs] { let v = self.v; destroy[fs] v }
struct W3<T>: destruct { v: Tracked[T] } drop[fs: Fs] { let v = self.v; destroy[fs] v }
fn main[al: Alloc]() -> Unit { with fs = FsLog { with lg = HLg {
    let w = W1<D> { v: None<D> };
    destroy[fs] w;
    let w2 = W2<D> { v: mutex(D { x: 1 }) };
    destroy[fs] w2;
    let w3 = W3<D> { v: tracked_arena[al]() };
    destroy[fs] w3
} } }
