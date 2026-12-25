// corpus.md §5.W.27 R-export-types ❌ R-ExportType: what crosses an export is what C holds: numbers, `Bool`, pointers to C storage and views of it; C promises no UTF-8, calls no closure, and lays out no struct of Weir's by value
//~ ERROR R-ExportType @9
//~ ERROR R-ExportType @10
//~ ERROR R-ExportType @11
//~ ERROR R-ExportType @12
//~ ERROR R-ExportType @13
//~ ERROR R-ExportType @14
struct P: forget copy { a: i32 }
export "C" fn text(s: Str) -> Int { 0 }
export "C" fn back(f: fn(Int) -> Int) -> Int { 0 }
export "C" fn whole(p: P) -> Int { 0 }
export "C" fn maybe(p: Option<&P>) -> Int { 0 }
export "C" fn words(v: &Slice char) -> Int { 0 }
export "C" fn name(p: &P) -> Str { "p" }
fn main() -> Int { 0 }
