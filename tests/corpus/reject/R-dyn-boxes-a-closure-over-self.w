// corpus.md §5.K.207 R-dyn-boxes-a-closure-over-self ❌ R-Dyn: a clause boxes a closure that writes by `self.h`, a field that borrows
// A borrow read off the state is a capture like another.
//~ ERROR R-Dyn @5
effect Poke { tail op poke() -> Int; }
handler HP[al: Alloc](mut h: &mut Int) for Poke { tail poke() { let d = dyn[al] mut || -> Unit { *self.h = 5; }; d(); destroy[al] d; 1 } }
fn main() -> Int { 1 }
