// corpus.md §5.J R-envelope-let-bound ❌ R-Envelope: a closure bound by a `let` typed `fn(Int) -> Int within names except {Net}` performs a `Net` op (decision 7158)
// A closure meeting a type written `fn(…) within B` is an extent entered there, wherever that type is written, here a typed `let` (R-Envelope clause 12, R-BoundSupply clause 1). Before, only a callback parameter of a function or extern entered it, and the `let` held the closure to nothing. Unchecked, `effect-row` fires at the op inside the closure's call.
//~ ERROR R-Envelope @9
//~ UNCHECKED violation effect-row
effect Net { tail op get(k: Int) -> Int; }
handler N for Net { tail get(k: Int) { k } }
fn main() -> Int {
    with net = N {
        let f: fn(Int) -> Int within names except {Net} = |t: Int| -> Int { net.get(t) };
        f(1)
    }
}
//| effect Net {
//|     fn get(k: Int) -> Int;
//| }
//|
//| handler N for Net {
//|     fn get(k: Int) {
//|         k
//|     }
//| }
//|
//| fn main() -> Int {
//|     with net = N {
//|         let f: fn(Int) -> Int within names except {Net} = |t: Int| -> Int { net.get(t) };
//|         f(1)
//|     }
//| }
