// corpus.md §5.K.4 A-limit-nested-fn-types ✅ R-Envelope Each `within` after a chain of `fn` types is the limit of the innermost one whose slot is still open: the inner type takes `nodiv`, the outer `realtime`

// `weir elaborate` prints the parameter's type back as written (tests/roundtrip.rs `printed_types_reparse_to_themselves`).
limit nodiv = ground { halt };
fn take(p: fn() -> fn() -> Int within nodiv within realtime) -> Int { 0 }
fn main() -> Int { 0 }
