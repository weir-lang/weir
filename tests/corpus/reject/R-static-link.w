// corpus.md §5.V R-static-link ❌ W-Static, W-Link: an `extern static` is storage C defines, so it names C's symbol and its type is one C lays out; an `extern static` of a `static`'s own symbol has its type
//~ ERROR W-Static @7
//~ ERROR W-Static @8
//~ ERROR W-Link @9
//~ ERROR W-Link @10
//~ UNCHECKED violation raw
extern static environ: Ptr[foreign] u8;
extern static opts: Option<Int> link "opts";
static count: u64 link "shared_count";
extern static other: Int link "shared_count";
fn main() -> Int { let p = opts(); unsafe { match ptr_read(p) { Some(n) => n, None => 0 } } }
