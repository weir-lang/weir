// corpus.md §5.O.2 R-abort-path-copy-local ❌ R-Escape

// An abort ends the locals it unwinds as a block end does. A copy local is never dead, so at each abort to a `with` of this code `edge_check` rejects a local outside the unwound scopes that keeps a borrow of one, at its store (`unwound_holders`): `q` would keep a borrow of `x` past the `with` (§8.10). Borrow-liveness monitor. Variant R-abort-path-copy-local-callee. The abort to `h` unwinds the block that declares `x` while `q` holds a borrow of it (R-Escape at the store).
//~ ERROR R-Escape @12
//~ UNCHECKED violation borrow-liveness
effect E { fallible op f() -> Unit; }
handler Ab for E { fallible f() { abort(()) } }
fn main() -> Int {
    let y = 1;
    let q = &y;
    with h = Ab {
        { let x = 5; q = &x; h.f(); q = &y; () };
        ()
    };
    *q
}
//| effect E { fallible op f() -> Unit; }
//| handler Ab for E { fallible f() { abort(()) } }
//| fn main() -> Int {
//|     let y = 1;
//|     let q = &y;
//|     with h = Ab {
//|         { let x = 5; q = &x; h.f(); q = &y; () };
//|         ()
//|     };
//|     *q
//| }
