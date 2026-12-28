// corpus.md §5.K.4 R-loan-state-borrow-early-exit ❌ R-Loan: a `with` body writes the local its handler's state borrows and leaves by `break`, by `return` or by an abort past the `with`, on one path alone: the `finally` that runs there reads the local through the borrow
//~ ERROR R-Loan @12
//~ ERROR R-Loan @17
//~ ERROR R-Loan @22
// No loan of what the state's fields borrow has ended wherever code of the instance runs, each early exit among them (R-With clause 16). The path that stays writes nothing, so only the exit tells.
//~ UNCHECKED violation frozen-referent
effect E { tail op e() -> Int; }
handler H(r: &Int) for E { tail e() { *self.r } finally { let k = *self.r; if k > 5 { event("big") } else { () } } }
effect S { raise op stop() -> !; }
handler C for S { raise stop() { 0 } }
fn breaks() -> Int { let a = 1;
    loop { with h = H(&a) { if h.e() > 0 { a = 9; break } else { () } } };
    a
}
fn returns() -> Int {
    let a = 1;
    with h = H(&a) { if h.e() > 0 { a = 9; return 2 } else { () } };
    a
}
fn aborts() -> Int { with s = C {
    let a = 1;
    with h = H(&a) { if h.e() > 0 { a = 9; s.stop() } else { () } };
    a
} }
fn main() -> Int { breaks() +% returns() +% aborts() }
