// corpus.md §5.K.42 R-raw-ref-outlives-arena ❌ R-Escape: a `ptr_ref` of a slot in an arena's raw storage read after `destroy a`
// Decision 3185 (kills `raw.rs` `region_store_origins` → empty and its `Some(id)` arm deleted): a borrow of a raw slot depends on the owner of the slot's region (R-RawRegion), and `Ty::Borrow` carries no region, so only that dependency ends it with `a`. Raw monitor.
//~ ERROR R-Escape @12
//~ UNCHECKED violation raw
struct V: forget copy { n: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = with a { alloc_raw<V>[a.alloc](1usize) };
    unsafe { ptr_write(p, V { n: 5 }); };
    let r = unsafe { ptr_ref(p) };
    destroy a;
    r.n
}
