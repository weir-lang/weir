// corpus.md §5.R.8 A-exit-code-caught ✅ W-Root clause 4: a handler of `Exit` catches an exit as any `raise` (its clause's value is the `with`'s), and `main` returning `ExitCode` ends the run `exit <code>`, the normal path to a status
// `tool` exits 4 from inside a call; the test-style handler `Catch` turns the code into a value, so nothing is lost, and `main` hands it on as its `ExitCode`.
//~ OUTCOME exit 4
//~ TRACE caught
handler Catch for Exit { raise exit(code: u8) { event("caught"); code } }
fn tool[x: Exit]() -> u8 {
    x.exit(4u8);
    0u8
}
fn main() -> ExitCode {
    let c = with x = Catch { tool[x]() };
    ExitCode { code: c }
}

//| // surface A-exit-code-caught
//| // `tool` exits 4 from inside a call; `Catch` turns the code into a value, and `main` hands it on
//| // as its `ExitCode`, the normal path to a status.
//| handler Catch for Exit {
//|     raise fn exit(code: u8) {
//|         event("caught");
//|         code
//|     }
//| }
//|
//| fn tool() -> u8 with Exit {
//|     Exit.exit(4u8);
//|     0u8
//| }
//|
//| fn main() -> ExitCode {
//|     let c = with Catch { tool() };
//|     ExitCode { code: c }
//| }
