// corpus.md §5.M.4 R-parse-match-or-arm-binder ❌ PARSE (W-Match)

// An arm with several variants binds only `_`: its one body serves payloads of different variants.
//~ PARSE @6
enum E: forget copy { A(Int), B(Int) }
fn f(e: E) -> Int { match e { A(x) | B(x) => x } }
