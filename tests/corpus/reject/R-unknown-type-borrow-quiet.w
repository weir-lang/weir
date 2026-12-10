// corpus.md §5.K.14 R-unknown-type-borrow-quiet ❌ W-Name

// A local typed by an unknown type is an error value, and a borrow of it matches any expected type: only the W-Name is reported. (kills `src/check/mod.rs:141:9: delete match arm Ty::Boxed(_, t) | Ty::Borrow(_, t) | Ty::RRef(_, t) | Ty::Rc(t) | Ty::Cont(t, _) | Ty::Queue(t, _) in has_error`)
//~ ERROR W-Name @6
fn main() -> Int {
    let y: Foo = 1;
    let z: &Int = &y;
    1
}
//| fn main() -> Int {
//|     let y: Foo = 1;
//|     let z: &Int = &y;
//|     1
//| }
