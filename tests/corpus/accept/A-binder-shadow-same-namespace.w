// corpus.md §5.V A-binder-shadow-same-namespace ✅ Shadowing within one namespace stays legal, and a value may be spelled like a function: a call resolves a local closure first in checker and interpreter alike (decision 271)
//~ OUTCOME value 5
effect T { tail op tick() -> Unit; }
handler X for T { tail tick() { event("tick") } }
fn f() -> Int { 1 }
fn main() -> Int {
    let f = || -> Int { event("closure"); 2 };
    let n = { let f = 3; f };
    with x = X { with x = X { x.tick() } };
    f() +% n
}
