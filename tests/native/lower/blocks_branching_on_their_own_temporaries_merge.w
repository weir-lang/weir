// Decision 10618: blocks equal up to renaming the temporaries their terminators read merge.
// Replaces tests/native.rs `blocks_branching_on_their_own_temporaries_merge`.
fn pick(c: Bool, x: Int) -> Int {
    if c {
        if x < 5 { return 1 } else { return 2 }
    } else {
        if x < 5 { return 1 } else { return 2 }
    }
}
fn main() -> Int { pick(true, 3) +% pick(false, 7) }

//> outcome: value 3
//> trace:
