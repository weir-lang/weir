// corpus.md §5.K.80 A-finally-resume-own-read-before ✅ R-ShapeStable: R-finally-resume-own-shape's neighbour: `finally` reads `*p` before `resume k`, whose body replaces `self.e`
// The borrow is dead where the body runs. Value 0, the `park` clause's.
//~ OUTCOME value 0
enum Opt: forget copy { Full(Int), Empty }
effect E { once op park() -> Unit; tail op clear() -> Unit; }
handler H(mut e: Opt, mut q: Queue[Unit, once]) for E shared {
    once park() cont k { push(self.q, k); 0 }
    tail clear() { self.e = Empty }
    finally {
        match &self.e { Full(p) => { let v = *p; let k = pop(self.q); let r = resume k(()); () }, Empty => () };
        drop_empty(self.q)
    }
}
fn main() -> Int { with h = H(Full(4), queue()) { h.park(); h.clear(); 1 } }
