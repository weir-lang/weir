// corpus.md §5.O.2 A-resume-answer-finally-read ✅ R-resume-answer-store-self's neighbour: `finally` resumes the parked body and only reads the answer
// Decision 3662. The answer, `&z2`, is read where `finally` holds it and stored nowhere; the `with`'s value is the clause's, `self.z`. Value 2.
//~ OUTCOME value 2
struct Hd: forget { p: &Int }
effect E { once op go() -> Unit; }
handler H(mut r: &mut Hd, z: &Int, mut q: Queue[Unit, once]) for E {
    once go() cont k { push(self.q, k); self.z }
    finally { let k = pop(self.q); let v = resume k(()); let n = *v +% *self.r.p; drop_empty(self.q) }
}
fn main() -> Int {
    let z = 1;
    let hd = Hd { p: &z };
    let a = { let z2 = 5; let o = with h = H(&mut hd, &z, queue()) { h.go(); &z2 }; *o };
    a +% *hd.p
}
