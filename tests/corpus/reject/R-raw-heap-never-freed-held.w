// corpus.md §5.K.28 R-raw-heap-never-freed-held ❌ W-Type

// A heap raw allocation holds a `destruct` value and is never freed: the run ends with it (`raw`, from heap_sweep). The static error is an unrelated `let`. Interp 2206 (`raw_held(HEAP)` = false) would miss the report.
//~ ERROR W-Type @11
//~ UNCHECKED violation raw
effect Tick { tail op tick(n: Int) -> Unit; }
struct D: destruct { v: Int } drop[t: Tick] { t.tick(self.v) }
fn main[al: Alloc]() -> Int {
    let p = alloc_raw<D>[al](1usize);
    unsafe { ptr_write(p, D { v: 7 }); };
    let bad: Bool = 1;
    0
}
