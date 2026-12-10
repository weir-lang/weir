// corpus.md §5.K.33 R-raw-mutex-held ❌ W-Type: an unrelated `let`; unchecked, a heap raw allocation holding a `Mutex[D]` is never freed, and the `D` inside must be destroyed (raw monitor)
// (kills `src/interp/drop.rs:234:32: replace match guard !self.mutexes[*m].destroyed with false in M<'a, 'p, 't>::unmet_val`, `src/interp/drop.rs:234:32: delete ! in M<'a, 'p, 't>::unmet_val`, `src/interp/raw.rs:37:9: delete match arm Some(Value::Int(n)) in raw_index`) What a live `Mutex` must have destroyed is what its contents must, so the never-freed slot holds a value that must be destroyed. Unchecked, the unsuffixed count `1` is an `Int`, which `alloc_raw` takes as a `usize`.
//~ ERROR W-Type @10
//~ UNCHECKED violation raw
effect Tick { tail op tick(n: Int) -> Unit; }
struct D: destruct { v: Int } drop[t: Tick] { t.tick(self.v) }
fn main[al: Alloc]() -> Int {
    let p = alloc_raw<Mutex[D]>[al](1);
    unsafe { ptr_write(p, mutex(D { v: 7 })); };
    let bad: Bool = 1;
    0
}
