// corpus.md §5.K.34 R-expansive-new-variant ❌ W-Type clause 13: `new[al] Two<Option<T>>` instantiates the variant's enum, whose payload's drop glue calls `mk` again, one `Option` deeper each time
//~ ERROR W-Type @6
struct D<T: forget>: destruct { v: Int }
drop[a: Alloc] { mk<T>[a]() }
enum M<T: forget>: destruct { One(D<T>), Two }
fn mk<T: forget drops {al}>[al: Alloc]() -> Unit { let b = new[al] Two<Option<T>>; destroy[al] b }
fn main[a: Alloc]() -> Int { mk<Int>[a](); 0 }
