// corpus.md §5.J A-envelope-let-bound-quiet ✅ R-Envelope: R-envelope-let-bound's neighbour: the closure the typed `let` binds performs nothing (decision 7158)
// The closure's residual is empty, within `names except {Net}`.
//~ OUTCOME value 1
effect Net { tail op get(k: Int) -> Int; }
handler N for Net { tail get(k: Int) { k } }
fn main() -> Int {
    with net = N {
        let f: fn(Int) -> Int within names except {Net} = |t: Int| -> Int { t };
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
//|         let f: fn(Int) -> Int within names except {Net} = |t: Int| -> Int { t };
//|         f(1)
//|     }
//| }
