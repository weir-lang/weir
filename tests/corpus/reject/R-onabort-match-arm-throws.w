// corpus.md §5.T R-onabort-match-arm-throws ❌ R-OnAbort
//~ ERROR R-OnAbort @10
//~ UNCHECKED violation cleanup-escape
enum E: forget { A, B }
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
fn main[t: Throw]() -> Unit {
    let e = A;
    with c = Catch {
        c.throw("first") on_abort {
            match e { A => t.throw("second"), B => () }
        }
    }
}
