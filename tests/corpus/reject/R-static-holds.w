// corpus.md §5.V R-static-holds ❌ W-Static: a `static` outlives every borrow, region and capability, so a type holding one at any depth is refused, whatever its zeros are (clause 2)
// Unchecked, `keep` leaves a borrow of its argument's referent in `last` and `main` reads through it after the scope that held the referent.
//~ ERROR W-Static @8
//~ ERROR W-Static @10
//~ ERROR W-Static @12
//~ UNCHECKED violation borrow-liveness
enum Last: forget copy { Nothing, At(&Int) }
static last: Last;
enum Run: linear { Idle, Task(Cont[Int, once]) }
static run: Run;
enum Own: destruct { Empty, One(Arena[heap]) }
static own: Own;
fn keep(n: &Int) -> Unit { unsafe { ptr_write(last(), At(n)) } }
fn main() -> Int {
    { let x = 5; keep(&x) };
    match unsafe { ptr_read(last()) } { Nothing => 0, At(n) => *n }
}
