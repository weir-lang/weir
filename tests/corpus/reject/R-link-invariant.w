// corpus.md §5.W.27 R-link-invariant ❌ W-Link, W-Static, R-ExportType: a struct with an `invariant` is no C storage, and a `static` holds one only where zeros keep it, since every read of the struct assumes it
// `Span` says `lo < hi`, by which an index `hi - 1` needs no check: C could write any two numbers through line 9's `&mut` or hand them to line 10's export, and line 11's zeros say `0 < 0`. `Level`'s zeros keep its own (line 13).
//~ ERROR W-Link @9
//~ ERROR R-ExportType @10
//~ ERROR W-Static @11
struct Span: forget copy invariant lo < hi { lo: usize, hi: usize }
struct Level: forget copy invariant lvl <= 3usize { lvl: usize }
fn last(s: &Span) -> usize ensures result < s.hi { s.lo }
extern "C" fn c_fill(s: &mut Span) -> Unit with {} link "c_fill" { () }
export "C" fn width(s: &Span) -> usize { s.hi -% s.lo }
static whole: Span;
fn main() -> Int { let p = whole(); if ptr_is_null(p) { 0 } else { 1 } }
static level: Level;
