// corpus.md §5.K.4 R-owner-param-backing-loan ❌ R-HandOut, R-Loan, R-Loan, R-Loan, R-Loan, R-Loan
// A callee allocates through a borrowed pool (`grow`), through a holder's pool (`grow_h`) or releases an arena it is handed (`rel`), and a clause allocates through a tracked arena it is handed (`Gr.put`), each while `r` borrows `p`'s state, which `t`'s clauses enter (decision 699): the callee's summary says it enters the backing of that parameter (`enters_backings`), the op's parameter type that the clause may, and the call or perform enters the argument's backings. An implicit release at a block's end enters them too (`inner`). Receiver-loan monitor.
//~ ERROR R-HandOut @11
//~ ERROR R-Loan @29
//~ ERROR R-Loan @30
//~ ERROR R-Loan @40
//~ ERROR R-Loan @41
//~ ERROR R-Loan @52
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct B: forget { x: Int }
struct Hold: destruct { p: Pool, g: Option<Gen[home] Int> }
effect G { tail op put(a: Tracked) -> Unit; }
handler Gr for G { tail put(a: Tracked) { let r = alloc_ref(a, B { x: 1 }); destroy a } }
fn grow(q: &mut Pool) -> Unit { let g = gen_new(*q, 5); () }
fn grow_h(h: &mut Hold) -> Unit { let g = gen_new((*h).p, 5); () }
fn rel(a: Arena) -> Unit { () }
fn pools[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = pool[t]();
        let q = pool[t](); let h = Hold { p: q, g: None<Gen[q] Int> };
        let r = p.peek();
        grow(&mut a);
        grow_h(&mut h);
        let v = *r; destroy a; destroy h; v
    } }
}
fn arenas[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] { with gr = Gr {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        let k = tracked_arena[t]();
        let r = p.peek();
        rel(a);
        gr.put(k);
        *r
    } } }
}
fn inner[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let r: &Int = uninit;
        {
            let a = arena[t]();
            with a { let x = rc[a.alloc](5); destroy x; };
            r = p.peek();
        };
        *r
    } }
}
fn main[al: Alloc]() -> Int { pools[al]() +% arenas[al]() +% inner[al]() }
