// A `raise` clause whose value names its own `let`s and an owner it creates: the `with`'s answer
// type is inferred from them, not from the body's `!` (generator seed 817).
// Replaces tests/native.rs `raise_clause_answer_from_clause_locals_differential`.
struct N: forget { x: Int }
effect Bm { raise op boom(n: Int) -> !; }
handler HBm[al: Alloc] for Bm { raise boom(n: Int) { { let a = arena[al](); let r = alloc_ref(a, N { x: n }); r.x } } }
handler HGen for Bm { raise boom(n: Int) { let p = n +% 2; let q: Int = p +% 1; q } }
fn main[alloc: Alloc]() -> Int {
    let x = with b = HBm[alloc] { b.boom(5) };
    let y = with c = HGen { c.boom(4) };
    x +% y
}

//> outcome: value 12
//> trace:
