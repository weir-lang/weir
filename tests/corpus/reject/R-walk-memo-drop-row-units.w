// corpus.md §5.K.43 R-walk-memo-drop-row-units ❌ R-DropRow: a unit's drop row of a type is kept for that unit alone, its glue reads made again: `H`'s row, walked in `one` and used again there, is the same in `two` and `three`, each missing another capability its glue or a field's needs
// `R`'s glue destroys an `R` while its own check is under way, `K<T>`'s row reaches a type parameter and reads the scope, `K<H>`'s reaches `R` through `H` (`Checker::walked_drop_row`, decision 8821): `two` lacks `Free[heap]`, `three` lacks `Lg`, `seven` lacks `Free[heap]`.
//~ ERROR R-DropRow @15
//~ ERROR R-DropRow @16
//~ ERROR R-DropRow @20
effect Lg { tail op log(m: Str) -> Unit; }
struct R: destruct { n: Int, next: Option<Box[heap] R> } drop[f: Free[heap]] {
    let k = R { n: 0, next: None<Box[heap] R> };
    destroy[f] k
}
struct G: destruct { m: Str } drop[l: Lg] { l.log(self.m) }
struct H: destruct { g: G, r: R } drop[l: Lg] { let g = G { m: "h" }; destroy[l] g }
struct K<T>: destruct { t: T, g: G } drop[l: Lg] { l.log("k") }
fn one[f: Free[heap], l: Lg](h: H, i: H) -> Unit { destroy h; destroy i }
fn two[l: Lg](h: H) -> Unit { destroy h }
fn three[f: Free[heap]](h: H) -> Unit { destroy h }
fn four[f: Free[heap], l: Lg](r: R, g: G, h: H) -> Unit { destroy r; destroy g; destroy h }
fn five<T: drops {l}>[l: Lg](x: K<T>, y: K<T>) -> Unit { destroy x; destroy y }
fn six<T>[l: Lg](x: K<T>) -> Unit { destroy x }
fn seven[l: Lg](x: K<H>) -> Unit { destroy x }
fn main() -> Int { 1 }
