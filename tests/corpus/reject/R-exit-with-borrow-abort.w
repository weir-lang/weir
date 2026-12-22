// corpus.md §5.G R-exit-with-borrow-abort ❌ R-Escape: an abort crossing a `with` runs the guards inside it, then its `finally`, which reads the `l` a guard destroyed
//~ ERROR R-Escape @13
//~ UNCHECKED violation object-liveness
struct S: destruct { n: Str } drop { event(self.n) }
effect Nop { tail op nop() -> Int; }
handler O(b: &S) for Nop { tail nop() { 1 } finally { event(self.b.n) } }
handler Catch for Throw { raise throw(m: Str) { 9 } }
fn main() -> Int {
    with t = Catch {
        let l = S { n: "l" };
        let r = with o = O(&l) {
            let c = o.nop();
            if c == 1 { t.throw("x") on_abort { destroy l } } else { c }
        };
        destroy l;
        r
    }
}
