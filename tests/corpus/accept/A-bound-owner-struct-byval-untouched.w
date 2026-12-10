// corpus.md §5.E A-bound-owner-struct-byval-untouched ✅ R-BoundSupply: R-bound-owner-struct-byval with a callee that hands the struct back, never allocating through or releasing its arena (decision 6443)
// Rewritten over an owner from the budget case A-budget-inline-struct-byval-untouched. The callee's summary enters nothing the argument holds, so the arena brings `soft` nothing (R-BoundSupply clause 2).
//~ OUTCOME value 1
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
struct HB: forget { a: Arena, n: Int }
fn g(h: HB) -> HB within soft { h }
fn main[al: Alloc]() -> Int { with bk = Bk[al] { let h = HB { a: arena[bk](), n: 1 }; let h2 = g(h); h2.n } }
