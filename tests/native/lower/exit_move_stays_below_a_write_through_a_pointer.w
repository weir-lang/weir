// Decision 10618: a move into an exit goes up only past statements that cannot reach its locals.
// Replaces tests/native.rs `exit_move_stays_below_a_write_through_a_pointer`.
fn bump(r: &mut Int) -> Unit { *r = *r +% 1 }
fn f(c: Bool) -> Int {
    let t = 1;
    let r = &mut t;
    if c { return 0 } else { () };
    bump(r);
    t
}
fn main() -> Int { f(false) }

//> outcome: value 2
//> trace:
