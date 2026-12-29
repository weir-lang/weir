// corpus.md §5.K.17 R-escape-owner-that-an-abort-to-a-guard-releases-late ❌ R-Bound: an abort leaves the scope of an owner whose backing is gone, and a guard around it answers (R-Escape clause 10, decision 17064)
//~ ERROR R-Bound @8
//~ UNCHECKED outcome
struct Q: forget copy { x: Int }
effect Ex { raise op boom() -> !; }
handler Catch for Ex { raise boom() { 7 } }
fn order[al: Alloc, c: Ex]() -> Int { let a = arena[al](); { let k = None<Arena>(); with a { let b = arena[a.alloc](); k = Some<Arena>(b) }; destroy a; c.boom(); 2 } on_abort { () }; 2 }
fn main[al: Alloc]() -> Int { with c = Catch { order[al, c]() } }
