// corpus.md §5.V R-prelude-panic-redeclared ❌ W-Name
// A user `effect Panic` with a `tail` op returning `Int`, and handlers named like the prelude's, replaced them in the checker, while `unwrap` still performs the prelude's `panic` and resumes with its answer: `b` was `5`, not a `Bool` (decision 245; ill-formed run).
//~ ERROR W-Name @7
//~ ERROR W-Name @8
//~ ERROR W-Name @9
//~ UNCHECKED ill-formed
effect Panic { tail op panic(m: Str) -> Int; }
handler PanicIsFatal[f: Fatal] for Panic { tail panic(m: Str) { 0 } }
handler RtFailsafe[a: Signal, p: Process] for Panic { tail panic(m: Str) { 0 } }
handler Soft for Panic { tail panic(m: Str) { 5 } }
fn main() -> Int {
    with p = Soft {
        let b = unwrap<Bool>[p](None<Bool>());
        if b { 1 } else { 2 }
    }
}
