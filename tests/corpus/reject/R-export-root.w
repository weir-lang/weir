// corpus.md §5.W.27 R-export-root ❌ R-ExportRoot: the root supplies an export's capabilities, and only those no abort leaves by, that need no start, and that several of C's threads may use at once
// `Throw` and `Exit` would unwind into C, `Log`'s linked handler is exclusive, and `Ask` has no root handler, which its use in the body does not repeat.
//~ ERROR R-ExportRoot @11
//~ ERROR R-ExportRoot @12
//~ ERROR R-ExportRoot @13
//~ ERROR R-ExportRoot @14
effect Ask { tail op ask() -> Int; }
effect Log { tail op log() -> Int; }
handler LogLib for Log link { tail log() { 1 } }
handler LogSim for Log model { tail log() { 1 } }
export "C" fn throws[t: Throw]() -> Int { t.throw("into C") }
export "C" fn exits[x: Exit]() -> Int { x.exit(3) }
export "C" fn logs[l: Log]() -> Int { l.log() }
export "C" fn asks[a: Ask]() -> Int { a.ask() }
fn main() -> Int { 0 }
