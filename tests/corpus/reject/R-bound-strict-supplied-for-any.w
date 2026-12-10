// corpus.md §5.P R-bound-strict-supplied-for-any ❌ R-Bound

// `fn h[io: Io](x: Int) -> Int { let r = rc[al](x); io.readable() on_abort { destroy r }; let v = *r; destroy r; v }` infers `any` for `io` and is supplied a `strict` handler whose clause resumes without migrating: the bound is checked against the declared policy (`CapSig::migrates`), not against what the clause does. `h` infers `any` for `io`; `Strict` is a `strict` handler whose clause never migrates, and the bound follows the declared policy.
//~ ERROR R-Bound @7
handler Strict for Io shared strict { once readable() cont k { resume k(()) } }
fn h[io: Io, al: Alloc, fr: Free](x: Int) -> Int { let r = rc[al](x); io.readable() on_abort { destroy r }; let v = *r; destroy r; v }
fn main[al: Alloc, fr: Free]() -> Int { with s = Strict { h[s, al, fr](1) } }
