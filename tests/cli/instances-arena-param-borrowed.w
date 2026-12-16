// An arena passed by value takes its caller's region: `k`'s borrow of its parameter and `main`'s borrow of the arena name one region, so `rda` is one instance.
fn rda(o: &Arena[_]) -> Int { 1 }
fn k<r: region>(a: Arena[r]) -> Int { let n = rda(&a); destroy a; n }
fn main[al: Alloc]() -> Int { let a = arena[al](); let m = rda(&a); m +% k(a) }
