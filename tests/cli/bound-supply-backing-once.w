limit soft = names only {Alloc} ground {};
struct Q: forget copy { x: Int }
fn g(f: fn() -> Int) -> Int within soft { f() }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    g(|| -> Int { let q = alloc_ref(a, Q { x: 1 }); q.x })
}
