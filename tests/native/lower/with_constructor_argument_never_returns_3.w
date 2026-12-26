// A `with` whose constructor arguments never all return installs nothing: a `return`, a `break`
// or a `fallible` clause's abort in an argument leaves past the `with`, its handler's `finally`
// never runs, and an arena live across it, or moved into an earlier argument (`Ha(mutex(a),
// …)`), goes back through its backing (`free`, traced) where the interpreter releases it.
// Replaces tests/native.rs `with_constructor_argument_never_returns`.
effect Peek { tail op peek() -> &Int; }
handler P(n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); event("free"); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect E { tail op get() -> Int; }
handler H(n: Int) for E { tail get() { self.n } finally { event("finally") } }
handler Ha(m: Mutex[Arena], n: Int) for E { tail get() { self.n } finally { event("finally") } }
effect Fail { fallible op fail(m: Int) -> Int; }
handler Catch for Fail { fallible fail(m: Int) { abort(m) } }
fn mk[t: Alloc]() -> Arena { let a = arena[t](); with a { let x = rc[a.alloc](5); destroy x; }; a }
fn by_return[t: Alloc]() -> Int { let a = mk[t](); let r = with h = H(return 7) { h.get() }; r }
fn by_break[t: Alloc]() -> Int {
    loop { let a = mk[t](); let r = with h = H(break 30) { h.get() }; event("unreached") }
}
fn arena_then_return[t: Alloc]() -> Int { let a = mk[t](); with h = Ha(mutex(a), return 8) { h.get() } }
fn main[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        with c = Catch { let a = mk[t](); let r = with h = H(c.fail(400)) { h.get() }; r }
    } }
}

//> outcome: value 400
//> trace: free
