// An arena dropped without a `destroy` hands its chunks back through its backing wherever the
// interpreter's `dropped` releases it, not only at a binding's scope end.
// Replaces tests/native.rs `dropped_arena_goes_back_through_its_backing`.
effect Peek { tail op peek() -> &Int; }
handler P(n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); event("free"); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Ex { raise op boom() -> !; }
handler Catch for Ex shared { raise boom() { 7 } }
effect E { tail op e() -> Unit; }
effect Tk { tail op take(a: Arena, n: Int) -> Int; }
handler TkH for Tk { tail take(a: Arena, n: Int) { forget a; n } }
handler Km(m: Mutex[Arena]) for E { tail e() { () } }
struct Hold: forget { o: Arena, n: Int }
enum Two: forget { T(Arena, Int), N }
enum Three: forget { A(Arena), B(Arena), C }
fn take2(a: Arena, n: Int) -> Int { forget a; n }
fn mk[t: Alloc]() -> Arena { let a = arena[t](); with a { let x = rc[a.alloc](5); destroy x; }; a }
fn ret_local[t: Alloc]() -> Int { let a = mk[t](); if coin() { 1 } else { return 2 } }
fn ret_inner[t: Alloc]() -> Int { let a = mk[t](); { let b = a; return 2 } }
fn ret_param(a: Arena) -> Int { return 2 }
fn ret_loop[t: Alloc]() -> Int { loop { let a = mk[t](); return 2 } }
fn ret_args(a: Arena) -> Int { take2(a, { return 3 }) }
fn main[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = mk[t]();
        destroy a; let i = 0; loop { if i == 2 { break 5 } else { () }; i = i +% 1; mk[t]() }
    } }
}

//> outcome: value 5
//> trace: free, free, free
