// corpus.md §5.K.6 R-clause-raise-owner-param ❌ R-Escape
// As A-clause-owner-param-used with a `raise` clause: the owner `a` depends on its backing (R-Owner clause 5), which here is a `with` inside the body the abort unwinds, so the clause's parameter depends on what the perform site's frames held, which a `raise` clause runs after (decision 641). Ambient monitor.
//~ ERROR R-Escape @8
//~ UNCHECKED violation ambient
use std::alloc::{FixedBuffer};
struct P: forget { x: Int }
effect Boom { raise op boom(a: Arena) -> !; }
handler H for Boom { raise boom(a: Arena) { let r = alloc_ref(a, P { x: 3 }); r.x } }
fn main[p: Process]() -> Int {
    let buf = array_repeat(0u8, 4096);
    with b = H { with al = FixedBuffer[p](array_view_mut(&mut buf), 0usize) { b.boom(arena[al]()) } }
}
