// corpus.md §5.J R-dyn-own-params-reenter ❌ R-Dyn: a boxed closure hands an op of one of its capability parameters a closure that enters the other, and a call supplies one instance for both (decision 16151)
// The box's type does not show the pair (R-NoReentry clause 9). Unchecked, `q` runs while `p` holds `&mut self.n`.
//~ ERROR R-Dyn @9
//~ UNCHECKED violation receiver-loan
// --- shared setup ---
effect P { tail op p(f: fn() -> Int) -> Int; tail op q() -> Int; }
handler HP(mut n: Int) for P { tail p(f: fn() -> Int) { let r = &mut self.n; let v = f(); *r = *r +% 1; v +% *r } tail q() { self.n = self.n +% 10; self.n } }
fn main[al: Alloc, fr: Free]() -> Int { with a = HP(0) {
    let g = dyn[al] fn[c: P any, d: P any] || -> Int { c.p(|| -> Int { d.q() }) };
    let v = g[a, a]() on_abort { destroy[fr] g };
    destroy[fr] g;
    v
} }
