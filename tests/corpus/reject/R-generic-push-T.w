// corpus.md §5.V R-generic-push-T ❌ R-ContCapture
// A function owns no continuation (`ctx.resume_site` is false), so `push(q, k)` in a generic helper `stash<T>(q: &mut Queue[T, once], k: Cont[T, once])` is rejected (R-ContCapture; cont-capture monitor when `finally` resumes `k` after its block local `x` ended).
//~ ERROR R-ContCapture @6
//~ UNCHECKED violation cont-capture
effect Park<T> { once op park() -> T; }
fn stash<T>(q: &mut Queue[T, once], k: Cont[T, once]) -> Unit { push(q, k) }
handler Escape<T: copy>(q: &mut Queue[T, once], def: T) for Park<T> {
    once park() cont k { stash<T>(self.q, k); self.def }
}
handler Outer(mut q: Queue[Int, once]) for Park<Int> {
    once park() cont k {
        {
            let x = 5;
            with p = Escape<Int>(&mut self.q, 0) { let r = &x; let v = p.park(); let y = *r; v }
        };
        cancel k;
        0
    }
    finally { let k = pop(self.q); resume k(1); drop_empty(self.q) }
}
fn main() -> Int {
    with o = Outer(queue()) { o.park() }
}
