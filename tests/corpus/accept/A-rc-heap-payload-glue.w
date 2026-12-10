// corpus.md §5.D A-rc-heap-payload-glue ✅ a heap `Rc` of a payload with drop glue runs the glue at its last handle
//~ TRACE stats
// Was R-rc-forget-glue (decision 399): a heap cell's payload had to need no destruction because a cycle never releases it. A cycle now leaks the cells' memory and skips their payloads' glue, which only a linear value or a region owner could make unsound, and those stay rejected (R-RegionRef clause 10, decision 642).
//~ OUTCOME value 1
struct Stats: forget { hits: Int } drop { event("stats") }
fn main[alloc: Alloc, fr: Free]() -> Int { let c = rc[alloc](Stats { hits: 1 }); let h = (*c).hits; destroy c; h }
//| struct Stats: forget { hits: Int } drop { event("stats") }
//| fn main[alloc: Alloc, fr: Free]() -> Int { let c = rc[alloc](Stats { hits: 1 }); let h = (*c).hits; destroy c; h }
