// Arrays across suspensions natively (`arrays.rs`): an array local lives in a step frame across
// a `linear` op, and destroying an array whose glue suspends keeps its loop's index in the frame,
// element 0's glue first.
effect Flush { linear op flush(n: Int) -> Int; }
handler Flusher for Flush {
    linear flush(n: Int) cont k {
        if n == 0 { event("flush 0") } else { if n == 1 { event("flush 1") } else { event("flush 2") } };
        resume k(n +% 1)
    }
}
struct Conn: destruct { id: Int } drop[fl: Flush] { let _ = fl.flush(self.id); () }
fn work[fl: Flush]() -> Int {
    let xs = [10, 20, 30];
    let k = fl.flush(2);
    let cs = [Conn { id: 0 }, Conn { id: 1 }];
    destroy cs;
    array_get(&xs, 1usize) +% k
}
fn main() -> Int { with fl = Flusher { work[fl]() } }
