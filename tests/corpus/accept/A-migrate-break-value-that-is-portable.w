// corpus.md §5.S.2 A-migrate-break-value-that-is-portable ✅ the value of a `break` that leaves the `with` of an executor whose tasks migrate is an `Int`
//~ OUTCOME value 4
fn main() -> Int { loop { with io = WorkStealing { io.readable(); break 4 } } }
