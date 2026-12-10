// corpus.md §5.W.16 A-const-calls-handler ✅ R-Comptime: an initialiser runs a `linear` generator handler over an arena from `ct`

// `total` installs `Sum`, whose `linear` clause adds each yielded value into a cell boxed in an arena that the compile-time root's `Alloc` backs, so the arena's storage is in `ct`. `TOTAL` is that run's value; `main` runs the same function under the run-time root and compares. Value 0 + 1 + 2 + 3 + 4 = 10.
// --- shared setup ---
struct Cell: forget { n: Int }
effect Yield { linear op yield(v: Int) -> Unit; }
handler Sum(mut c: &mut Cell) for Yield { linear yield(v: Int) cont k { self.c.n = self.c.n +% v; resume k(()) } }
fn gen[g: Yield](n: Int) -> Unit {
    let i = 0;
    loop { if i < n { g.yield(i); i = i +% 1; } else { break } }
}
fn total[al: Alloc](n: Int) -> Int {
    let a = arena[al]();
    with a {
        let b = new[a.alloc] Cell { n: 0 };
        with s = Sum(&mut *b) { gen[s](n) };
        let r = (*b).n;
        destroy b;
        r
    }
}
// --- case ---
//~ OUTCOME value 10
const TOTAL: Int = total[Alloc](5);
fn main[al: Alloc]() -> Int { if TOTAL == total[al](5) { TOTAL } else { 0 } }
//| const TOTAL: Int = total(5);
//| fn main() -> Int with Alloc { if TOTAL == total(5) { TOTAL } else { 0 } }
