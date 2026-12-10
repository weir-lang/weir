// corpus.md §5.K.19 R-slot-empty-forget-destroy-drop ❌ R-Forget, R-Linear

// --- case ---
// Three empty continuation tables: `forget` and `destroy` abandon no continuation, so the run reaches the third's scope end. Unchecked, linear monitor. (executor mutation pass; kills the `holds_conts` guards of `dropped`, `leak` and `destroy` → `true`, and `dropped`'s `Value::Slots(_)` arm deleted) Three empty continuation tables: `forget a` and `destroy b` abandon no continuation, so the run reaches `c`'s scope end, which the linear monitor reports.
//~ ERROR R-Forget @10
//~ ERROR R-Linear @11
//~ ERROR R-Linear @12
//~ UNCHECKED violation linear
fn main[al: Alloc]() -> Int {
    let a: Slots[Unit, once] = slots[al](); forget a;
    let b: Slots[Unit, once] = slots[al](); destroy b;
    let c: Slots[Unit, once] = slots[al]();
    0
}
