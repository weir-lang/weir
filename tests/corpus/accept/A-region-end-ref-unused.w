// corpus.md §5.K.15 A-region-end-ref-unused ✅ `x: Ref[a] P` outlives the block that moves owner `a` into `b`, but nothing names it later

// `outlives_region` checks only locals that are live later or owed (decision 113). (kills `src/check/block.rs:303:71: replace || with &&`) `x: Ref[a] P` outlives the block that moves owner `a` into `b`, but nothing names it later (R-Escape bounds live values only).
//~ OUTCOME value 1
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let x = alloc_ref(a, P { x: 1 });
    let y = x.x;
    { let b = a; () };
    y
}
//| let y = x.x; { let b = a; () }; y
