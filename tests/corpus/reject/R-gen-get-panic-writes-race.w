// corpus.md §5.K.33 R-gen-get-panic-writes-race ❌ R-Par: `gen_get[c]` on a freed handle runs `c`'s clause, which writes the pool node the other `par` branch reads
// (kills `src/check/builtins.rs:2816:9: replace Checker<'p>::panic_writes with ()`, which R-gen-get-panic-writes no longer kills since decision 6580 ends its loan where `c` is entered) the panic site writes what its handler's clause writes (`panic_writes`, R-Spawn): `P`'s clause sets the node `g` through `gen_set`, a region write the branches share, and no loan stands for it. Unchecked, the clause's write races the other branch's read.
//~ ERROR R-Par @17
//~ UNCHECKED violation data-race
struct Node: forget copy { v: Int }
effect E { tail op run() -> Int; }
handler P[pn: Panic](g: Gen[_] Node) for Panic {
    raise panic(m: Str) { let o = gen_set[pn](self.g, Node { v: 9 }); 0 }
}
handler C[th: Threads, al: Alloc, pn: Panic] for E shared cross {
    tail run() {
        let p = pool[al]();
        let g = gen_new(p, Node { v: 0 });
        let h = gen_new(p, Node { v: 1 });
        let x = gen_free[pn](p, h);
        par[th] i in 0..2 {
            if i == 0 { with c = P[pn](g) { let n = gen_get[c](h); 0 }; () } else { let v = gen_get[pn](g).v; () }
        };
        destroy p;
        0
    }
}
fn main[th: Threads, al: Alloc, pn: Panic]() -> Int { with c = C[th, al, pn] { c.run() } }
