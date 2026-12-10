// corpus.md §5.D.1 A-op-origin-own-copy-cancel ✅ R-Escape
// A copy of the own continuation can be cancelled as the own continuation can: `cancel k2` is accepted, value 0.
//~ OUTCOME value 0
effect Pick { once op pick(x: &Int) -> &{x} Int; }
handler H(n: Int) for Pick {
    once pick(x: &Int) cont k { let k2 = k; cancel k2 }
}
fn main() -> Int { let v = 5; with h = H(9) { let r = h.pick(&v); () }; 0 }
