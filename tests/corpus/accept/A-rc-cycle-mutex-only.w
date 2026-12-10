// corpus.md §5.K.52 A-rc-cycle-mutex-only ✅ R-RegionRef: an `Rc` cell whose payload's `Mutex` holds a clone of the cell is a leaked cycle through objects alone, and the box in its payload leaks with it
// (times out `src/interp/drop.rs:95:49: replace match guard !objs.contains(&o) with true in M<'a, 'p, 't>::cycle_leaked`: the walk revisits the cell forever) `cycle_leaked` visits each object once, which is what ends its walk on a cycle with no raw allocation in it (value 1).
//~ OUTCOME value 1
struct V: forget { x: Int }
struct N: destruct { b: Box[home] V, next: Mutex[Option<Rc[home] N>] }
fn main[al: Alloc, fr: Free, l: Lock]() -> Int {
    let c = rc[al](N { b: new[al] V { x: 1 }, next: mutex(None<Rc[heap] N>) });
    let old = l.with_lock(&(*c).next, |o: &mut Option<Rc[heap] N>| -> Option<Rc[heap] N> { replace(o, Some<Rc[heap] N>(rc_clone(&c))) });
    destroy old;
    destroy c;
    1
}
