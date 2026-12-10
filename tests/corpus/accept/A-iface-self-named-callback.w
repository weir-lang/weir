// corpus.md §5.P.3 A-iface-self-named-callback ✅ R-Interface: a callback parameter named `__self`, a method receiver's name, prints in its `callback` line as `self`, as every other line names the receiver, so the interface reads back
// The `callback` line printed the parameter's raw name, `callback __self: envelope {A, S}`, which the reader, taking `self` for the receiver, could not name, so a debug build's read-back check on every printed interface panicked (found by `cargo test --test mutate` at WEIR_MUT_SEED=1, a mutant giving `Buf::push_within_capacity`'s receiver a `fn` type). Value 1.
//~ OUTCOME value 1
pub fn f(__self: fn(Int) -> Bool) -> Bool {
    __self(1)
}

fn main() -> Int {
    if f(|x: Int| -> Bool { x == 1 }) { 1 } else { 0 }
}
