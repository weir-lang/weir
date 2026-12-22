effect Q { raise op quit(m: Str) -> !; fallible op get(k: Int) -> Int; }
handler H for Q {
    raise quit(m: Str) { event("clause"); 1 }
    fallible get(k: Int) { if k < 3 { event("abort"); abort(7) } else { k } }
    finally { event("finally") }
}
fn f[q: Q](k: Int) -> Int { let a = q.get(k) on_abort { event("guard") }; if a < 5 { q.quit("m") on_abort { event("guard2") } } else { a } }
fn main() -> Int { let a = with q = H { f[q](1) }; let b = with q = H { f[q](4) }; let c = with q = H { f[q](9) }; a +% b +% c }
