// corpus.md §5.L.3 A-pending-portable-arg ✅ R-Migrate

// A held argument that is portable may cross a migration in a later argument (`value 2`).
//~ OUTCOME value 2
struct P: forget { x: Int }
fn rd(p: P, x: Int) -> Int { p.x +% x }
handler Hop for Io shared strict { once readable() cont k { migrate(); resume k(()) } }
fn mig() -> Int { with io = Hop { io.readable() }; 1 }
fn main() -> Int {
    let p = P { x: 1 };
    rd(p, mig())
}
//| let p = P { x: 1 }; rd(p, mig())
