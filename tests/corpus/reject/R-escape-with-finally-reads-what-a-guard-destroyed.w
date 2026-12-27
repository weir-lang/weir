// corpus.md §5.S.2 R-escape-with-finally-reads-what-a-guard-destroyed ❌ R-Escape: inside a closure, an abort leaves a `with` whose `finally` reads a local that the guard nearer the abort destroyed
//~ ERROR R-Escape @13
//~ UNCHECKED violation object-liveness
struct S: destruct { n: Str } drop { event(self.n) }
effect Nop { }
handler O(b: &S) for Nop { finally { event(self.b.n) } }
handler Catch for Throw { raise throw(m: Str) { 9 } }
fn call(f: fn() -> Int) -> Int { f() }
fn main() -> Int {
    with t = Catch {
        call(|| -> Int {
            let l = S { n: "l" };
            with o = O(&l) { t.throw("x") on_abort { destroy l } }
        })
    }
}
