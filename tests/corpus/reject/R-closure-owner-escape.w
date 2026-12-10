// corpus.md §5.K.14 R-closure-owner-escape ❌ R-Escape, R-Owner

// A closure depends on a region owner it only activates (`with r`, `with s`), so calling it after the owner is destroyed or moved is R-Escape. (kills `src/check/walk.rs:104:9: delete match arm ExprKind::Activate{region, ..} in names_in_block`)
//~ ERROR R-Owner @12
//~ ERROR R-Owner @13
//~ ERROR R-Escape @16
//~ ERROR R-Escape @17
//~ UNCHECKED violation object-liveness
fn main[al: Alloc]() -> Int {
    let r = tracked_arena[al]();
    let s = arena[al]();
    let f = || -> Int { with r { 1 } };
    let g = || -> Int { with s { 2 } };
    destroy r;
    let t = s;
    let a = f();
    let b = g();
    a +% b
}
//|     let r = tracked_arena();
//|     let s = arena();
//|     let f = || -> Int { with r { 1 } };
//|     let g = || -> Int { with s { 2 } };
//|     destroy r;
//|     let t = s;
//|     let a = f();
//|     let b = g();
