// corpus.md §5.K.196 A-mut-gate-exit-code-struct ✅ W-Root clause 4: only a `main` returning the prelude's `ExitCode` ends the run `exit <code>`; a struct of its own whose first field is a `u8` is a value
// (kills `src/interp/files.rs:1735:55: replace match guard is_code with true in M<'a, 'p, 't>::exit_code_of`, as of 84896eb4, under which the run ended `exit 3`)
//~ OUTCOME value Code { .. }
struct Code: forget { c: u8 }
fn main() -> Code { Code { c: 3u8 } }
