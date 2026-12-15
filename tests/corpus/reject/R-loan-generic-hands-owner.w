// corpus.md §5.K.155 R-loan-generic-hands-owner ❌ R-HandOut, R-Loan: a generic function hands its `T` to code it does not see (a `canon E<T>` clause, a capability parameter's clause, a callback); called at `T = Arena` over the exclusive `Tr` while `r` borrows `p`'s state
// Decision 2905 (hole). The callee's summary did not say it enters the backing a value of its type parameter brings, so the call at `T = Arena` entered `Tr`, whose clauses enter `p`, while `r` was held. Now one predicate (the type is, holds or borrows an owner, or names a type parameter) decides every entry into unseen code and the summary's `enters the backing of`. Shapes: a canonical clause or a capability parameter's clause that destroys the arena or allocates through it, and a callback `fn(T)`. Receiver-loan monitor.
//~ ERROR R-HandOut @11
//~ ERROR R-Loan @33
//~ ERROR R-Loan @43
//~ ERROR R-Loan @52
//~ ERROR R-Loan @63
//~ ERROR R-Loan @74
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Consume<Self_> { tail op consume(x: Self_) -> Unit; }
handler DropIt<T> for Consume<T> { tail consume(x: T) { destroy x } }
canon Consume<Arena> = DropIt<Arena>;
effect Use<Self_> { tail op use_(x: Self_) -> Self_; }
handler UA for Use<Arena> { tail use_(x: Arena) { with x { let b = rc[x.alloc](5); destroy b }; x } }
canon Use<Arena> = UA;
fn eat<T: canon(Consume)>(x: T) -> Unit { with h = canon Consume<T> { h.consume(x) } }
fn eat2<T>[c: Consume<T>](x: T) -> Unit { c.consume(x) }
fn poke<T: canon(Use)>(x: T) -> T { with h = canon Use<T> { h.use_(x) } }
fn poke2<T>[c: Use<T>](x: T) -> T { c.use_(x) }
fn poke3<T>(x: T, g: fn(T) -> Int) -> Int { g(x) }
fn canon_destroy[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let b = rc[a.alloc](5); destroy b };
        let r = p.peek();
        eat<Arena>(a);
        *r
    } }
}
fn param_destroy[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t]();
        with a { let b = rc[a.alloc](5); destroy b };
        with h = DropIt<Arena> {
            let r = p.peek();
            eat2<Arena>[h](a);
            *r
        }
    } }
}
fn canon_alloc[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t]();
        let r = p.peek();
        let a2 = poke<Arena>(a);
        let n = *r;
        destroy a2;
        n
    } }
}
fn param_alloc[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t]();
        with h = UA {
            let r = p.peek();
            let a2 = poke2<Arena>[h](a);
            let n = *r;
            destroy a2;
            n
        }
    } }
}
fn callback[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t]();
        let r = p.peek();
        let z = poke3<Arena>(a, |x: Arena| -> Int { with x { let b = rc[x.alloc](5); destroy b }; 0 });
        z +% *r
    } }
}
fn main[al: Alloc]() -> Int { canon_destroy[al]() +% param_destroy[al]() +% canon_alloc[al]() +% param_alloc[al]() +% callback[al]() }
