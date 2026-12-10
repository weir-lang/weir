// corpus.md §5.W.18 A-dyn-field ✅ R-Dyn: an emitter holds its listener in a field and calls it through `&` (trace `got, got`)

// advrev2 i08_emitter's Rust shape: `struct Emitter { on_event: Box<dyn Fn(i64)> }`; a shared `dyn` box is called through a borrow of the field.
//~ OUTCOME value 0
//~ TRACE got, got
struct Emitter: destruct { on_event: Box[heap] dyn fn(Int) -> Unit }
fn emit(e: &Emitter, x: Int) -> Unit { let f = &e.on_event; f(x) }
fn main[al: Alloc, fr: Free]() -> Int {
    let e = Emitter { on_event: dyn[al] |x: Int| -> Unit { event("got") } };
    emit(&e, 1);
    emit(&e, 2);
    destroy e;
    0
}
