// corpus.md §5.K.208 R-linear-each-socket-told-at-its-own-pattern ❌ R-Linear: three nested matches bind a socket each and close none on the way that ends well: each is told at its own `match`
// Found by breaking the self-hosted check: with a mutant of `arm` (control.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Linear @9
//~ ERROR R-Linear @10
//~ ERROR R-Linear @11
//~ UNCHECKED outcome
fn main[sy: Sys]() -> Int {
    match sys_run[sy](op_listen(0x7f000001u32, 8080u16, 4)) {
        Ok(l) => match sys_run[sy](op_connect(0x7f000001u32, 0)) {
            Ok(cl) => match sys_run[sy](op_accept(&l)) {
                Ok(sv) => 0,
                Err(e) => e
            },
            Err(e) => { sys_run[sy](op_close(l)); 0 }
        },
        Err(e) => e
    }
}
