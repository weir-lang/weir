// corpus.md §5.L.4 A-op-result-helper-local ✅ R-Escape

// A helper reads its capability's op result before returning; its result borrows nothing. A helper reads its capability's op result before returning; nothing it returns borrows the instance.
effect Rd { tail op peek() -> &Int; }
handler H(n: Int) for Rd { tail peek() { &self.n } }
fn get[h: Rd]() -> Int { let p = h.peek(); *p }
fn main() -> Int { with h = H(5) { get[h]() } }
