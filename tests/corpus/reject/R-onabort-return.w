// corpus.md §5.U R-onabort-return ❌ R-OnAbort
//~ ERROR R-OnAbort @9
//~ UNCHECKED violation cleanup-escape

// `return 0` inside an `on_abort` block would jump past `K::Cleanup` and drop the pending unwind: rejected by R-OnAbort, and the interpreter fires cleanup-escape.
handler Catch for Throw { raise throw(m: Str) { 1 } }
fn main() -> Int {
    with t = Catch {
        t.throw("e") on_abort { return 0 };
        2
    }
}
