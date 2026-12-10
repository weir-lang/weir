// corpus.md §5.M.1 R-queue-place-errors ❌ R-ContCapture, W-Name, W-Type

// `push` stores into a queue place, and only an owned one (R-ContCapture); `pop` needs a queue behind its borrow; `drop_empty` of `self` needs a clause.
//~ ERROR R-ContCapture @10
//~ ERROR W-Type @10
//~ ERROR W-Type @14
//~ ERROR W-Name @15
//~ UNCHECKED ill-formed
effect Park { once op park() -> Unit; }
handler PH for Park { once park() cont k { push(queue(), k) } }
fn main() -> Unit {
    let x = 1;
    let r = &mut x;
    let k = pop(r);
    drop_empty(self.q);
    with p = PH { p.park() }
}
