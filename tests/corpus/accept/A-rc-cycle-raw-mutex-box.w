// corpus.md §5.K.52 A-rc-cycle-raw-mutex-box ✅ R-RegionRef: an `Rc` cell whose payload points at a raw slot holding the cell is a leaked cycle, and the box in its payload's `Mutex` leaks with it
// (kills `src/interp/drop.rs:88:9: replace M<'a, 'p, 't>::cycle_leaked -> (Vec<Id>, Vec<Id>) with (vec![], vec![])` and its three other constant results, `src/interp/drop.rs:95:49` (guard `false`, `delete !`), `src/interp/drop.rs:99:36` (guard `false`, `delete !`), `src/interp/drop.rs:102:45` (guard `false`, `delete !`), `src/interp/drop.rs:102:71: delete !`) The end-of-run sweep counts neither the box nor the raw allocation the cycle reaches (R-RegionRef clause 10, `cycle_leaked`), value 1.
//~ OUTCOME value 1
struct V: forget { x: Int }
struct N: destruct { m: Mutex[Box[home] V], p: Ptr[home] Rc[home] N }
fn main[al: Alloc]() -> Int {
    let p = alloc_raw<Rc[heap] N>[al](1usize);
    let m: Mutex[Box[heap] V] = mutex(new[al] V { x: 1 });
    let c = rc[al](unsafe { N { m: m, p: p } });
    unsafe { ptr_write(p, c); };
    1
}
