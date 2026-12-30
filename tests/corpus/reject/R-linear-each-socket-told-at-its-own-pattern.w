// corpus.md §5.K.208 R-linear-each-socket-told-at-its-own-pattern ❌ R-Linear: three nested matches bind a socket each and close none on the way that ends well: each is told at its own `match`
// Found by breaking the self-hosted check: with a mutant of `arm` (control.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Linear @9
//~ ERROR R-Linear @10
//~ ERROR R-Linear @11
//~ UNCHECKED outcome
fn main[sy: Sys]() -> Int {
    match sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => match sys_run[sy](op_connect(b"\x04\x00\x00\x00\x7f\x00\x00\x01", 9223372036854775807)) {
            Ok(cl) => match sys_run[sy](op_accept(&l, 9223372036854775807)) {
                Ok(sv) => 0,
                Err(e) => e
            },
            Err(e) => { sys_run[sy](op_close(l)); 0 }
        },
        Err(e) => e
    }
}
