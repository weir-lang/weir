// corpus.md §5.K.28 R-raw-arena-release-holds ❌ R-Escape

// A raw allocation in an arena holds a `destruct` value when the arena is destroyed: unchecked, the release reports it (`raw`). The pointer escapes the block (R-Escape). Interp 5474 (`raw_held` = false) would miss the report.
//~ ERROR R-Escape @14
//~ UNCHECKED violation raw
effect Tick { tail op tick(n: Int) -> Unit; }
struct D: destruct { v: Int } drop[t: Tick] { t.tick(self.v) }
fn main[al: Alloc]() -> Int {
    let p = {
        let s = arena[al]();
        let q = with s { alloc_raw<D>[s.alloc](1usize) };
        unsafe { ptr_write(q, D { v: 7 }); };
        destroy s;
        q
    };
    0
}
