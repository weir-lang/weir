// Decision 10618: two blocks that end alike share their tail only up to renaming the temporaries
// the tail itself writes.
// Replaces tests/native.rs `tails_differing_before_the_tail_stay_apart`.
struct D: destruct { n: Int } drop { if self.n == 1 { event("one") } else { event("two") } }
fn pick(c: Bool) -> Int {
    let a = D { n: 1 };
    let b = D { n: 2 };
    if c { destroy a; destroy b } else { destroy b; destroy a };
    0
}
fn main() -> Int { pick(true) +% pick(false) }

//> outcome: value 0
//> trace: one, two, two, one
