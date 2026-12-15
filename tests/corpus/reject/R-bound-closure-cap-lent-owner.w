// corpus.md §5.J R-bound-closure-cap-lent-owner ❌ R-HandOut, R-BoundSupply: a closure literal's own `Gb` capability parameter lends it the `&mut Option<Arena>` the handler's state holds, which it hands a function within `names only {Alloc, Free}`, over a backing whose clauses call a row-less extern (decision 10330)
// The closure was handed `h`, so the arena its op lends is out of its view (R-BoundSupply clause 4), as R-bound-op-lent-owner-unseen's is in a function: `rt` enters its backing, and nothing holds the closure within `soft`. Before, `h`'s state lent only what may reach a budget. Unchecked, the effect-row monitor fires inside `rt`.
//~ ERROR R-HandOut @10
//~ ERROR R-BoundSupply @20
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
effect Gb { tail op get() -> &mut Option<Arena>; }
handler HB(mut o: Option<Arena>) for Gb { tail get() { &mut self.o } finally { let x = self.o; destroy x } }
fn take(q: &mut Option<Arena>) -> Unit { match replace(&mut *q, None<Arena>()) { Some(e) => { let y = alloc_ref(e, Q { x: 1 }); destroy e }, None => () } }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
fn rt(q: &mut Option<Arena>) -> Unit within soft { take(q) }
fn app[g: Gb](f: fn[h: Gb any]() -> Unit) -> Unit { f[g]() }
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        with g = HB(Some<Arena>(arena[bk]())) {
            app[g](fn[h: Gb any] || -> Unit {
                let q = h.get();
                rt(q)
            })
        }
    };
    1
}
