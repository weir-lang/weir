// corpus.md §5.W.29 R-reserve-private ❌ R-UnusedCap clause 5: only a `pub fn` may `reserve` a capability: a private function has no callers outside its module to keep compatible, so its unused capability is deleted instead
// The same `reserve` on a `pub fn` is accepted (A-reserve-pub).
//~ ERROR R-UnusedCap @4
fn fetch[reserve n: Alloc](id: Int) -> Int { id }
fn main[al: Alloc]() -> Int { fetch[al](3) }
//| fn fetch(id: Int) -> Int with reserve Alloc {
//|     id
//| }
//| fn main() -> Int with Alloc {
//|     fetch(3)
//| }
