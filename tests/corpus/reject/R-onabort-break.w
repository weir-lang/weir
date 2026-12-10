// corpus.md §5.U R-onabort-break ❌ R-OnAbort
//~ ERROR R-OnAbort @10
//~ UNCHECKED violation cleanup-escape

// `break 0` inside an `on_abort` block would jump past `K::Cleanup` and drop the pending unwind: rejected by R-OnAbort, and the interpreter fires cleanup-escape.
handler Catch for Throw { raise throw(m: Str) { 1 } }
fn main() -> Int {
    with t = Catch {
        loop {
            t.throw("e") on_abort { break 0 }
        }
    }
}
