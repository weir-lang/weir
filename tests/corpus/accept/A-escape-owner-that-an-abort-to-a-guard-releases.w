// corpus.md §5.K.17 A-escape-owner-that-an-abort-to-a-guard-releases ✅ the same, where the backing is there still (decision 17064)
//~ OUTCOME value 7
struct Q: forget copy { x: Int }
effect Ex { raise op boom() -> !; }
handler Catch for Ex { raise boom() { 7 } }
fn order[al: Alloc, c: Ex]() -> Int { let a = arena[al](); { let k = None<Arena>(); with a { let b = arena[a.alloc](); k = Some<Arena>(b) }; c.boom(); 2 } on_abort { () }; 2 }
fn main[al: Alloc]() -> Int { with c = Catch { order[al, c]() } }
