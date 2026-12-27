// corpus.md §5.K.4 R-owned-struct-param-released ❌ R-Escape: a function handed a struct owning its home, bare, in the ambient region or in an `Option`, reads a node through a `Ref` it took out first, after the struct is gone
//~ ERROR R-Escape @10
//~ ERROR R-Escape @11
//~ ERROR R-Escape @12
//~ ERROR R-Escape @13
//~ UNCHECKED violation region-liveness
// The parameter bound no region, so the function took the home for its caller's, which outlives it (R-Home clause 13; hole 16801).
struct P: forget copy { x: Int }
struct WA: forget { r: Ref[home] P, a: Arena }
fn named<r: region>(w: WA[r]) -> Int { let z = w.r; destroy w; (*z).x }
fn ambient(w: WA) -> Int { let z = w.r; destroy w; (*z).x }
fn wrapped<r: region>(w: WA[r]) -> Int { let z = w.r; let o = Some<WA[r]>(w); destroy o; (*z).x }
fn inside<r: region>(o: Option<WA[r]>) -> Int { let z = match &o { Some(w) => w.r, None => loop {} }; destroy o; (*z).x }
fn main[al: Alloc]() -> Int { let a = arena[al](); let r = alloc_ref(a, P { x: 2 }); named(WA { r: r, a: a }) }
