// corpus.md §5.K.34 A-closure-repoint-state-other-type ✅ R-Loan: R-closure-repoint-state's neighbour: the state field the clause borrows `&mut` is a `Bool`, where no `&mut Int` points, so the re-pointed capture writes none of the state the closure reads
//~ OUTCOME value 5
fn ap(f: fn() -> Bool) -> Bool { f() }
effect E { tail op go() -> Int; }
handler H(mut x: Bool) for E {
    tail go() {
        let a = 1; let b = 2;
        let r = &mut a;
        let f = || -> Bool { let s = &self.x; *r = 5; *s };
        r = &mut b;
        let q = &mut self.x; *q = true;
        if ap(f) { b } else { 0 }
    }
}
fn main() -> Int { with h = H(false) { h.go() } }
