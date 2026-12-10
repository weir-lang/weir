// corpus.md §5.K.21 A-guard-rewrite-dropped-borrow ✅ R-guard-restore-dropped-borrow's neighbour: the guard stores `&z`, declared before the `with`, so on the abort path `o` holds `y` or `z`, both outliving it (value 7)
//~ OUTCOME value 7
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn risky[t: Throw](x: Int) -> Int { if x > 0 { t.throw("bad") } else { x } }
fn main() -> Int {
    let y = 0;
    let z = 7;
    let o = &y;
    let v = with t = Catch {
        let x = 5;
        o = &x;
        { o = &y; risky[t](1) } on_abort {
            o = &z
        }
    };
    *o +% v
}
