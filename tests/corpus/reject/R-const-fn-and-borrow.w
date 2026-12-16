// corpus.md §5.W.16 R-const-fn-and-borrow ❌ W-Const, R-Escape, W-Type: a `fn` value, a borrow other than a shared `&Slice u8`, and an `&mut Slice u8` are not frozen (decision 8931)
// A `fn` value is second-class (W-FnValue), so `F` is W-Const, its message naming the rewrite, a function item. Only a shared `&Slice u8` view is frozen, as a byte string's static view (R-Bytes): `I`, a borrow of an `Int`, and `M`, an exclusive view, are W-Const at their types (clause 6); their initialisers' own errors are reported beside. Static only.
//~ ERROR W-Const @9
//~ ERROR W-Const @10
//~ ERROR R-Escape @10
//~ ERROR W-Const @11
//~ ERROR W-Type @11
// --- case ---
const F: fn() -> Int = || -> Int { 1 };
const I: &Int = { let n = 1; &n };
const M: &mut Slice u8 = b"x";
fn main() -> Int { 1 }
//| const F: fn() -> i64 = || 1;
