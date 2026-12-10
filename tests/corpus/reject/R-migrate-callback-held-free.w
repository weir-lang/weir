// corpus.md §5.O.8 R-migrate-callback-held-free ❌ R-Migrate

// `fn run[a: Alloc, fr: Free](g: fn() -> Unit) -> Int { g(); let b = new[a] P { x: 1 }; let m = b.x; destroy b; m }` supplied `fr = MyFree[f]` and a closure that suspends on `WorkStealing`. The pin of `g` carries the token `run` uses after the call without naming it (migration monitor). After its call of `g`, `run` frees a box through `fr`, which it never names: the pin of `g` carries the token, and `main` supplies a closure that migrates with an exclusive `fr`.
//~ ERROR R-Migrate @16
//~ UNCHECKED violation migration
struct P: forget { x: Int }
handler MyFree[b: Free](tag: Int) for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
fn run[a: Alloc, fr: Free](g: fn() -> Unit) -> Int {
    g();
    let b = new[a] P { x: 1 };
    let m = b.x;
    destroy b;
    m
}
fn main[a: Alloc, f: Free]() -> Int {
    with fr = MyFree[f](0) { with io = WorkStealing { run[a, fr](|| -> Unit { io.readable() }) } }
}
