// corpus.md §5.K.208 A-store-entry-of-glue-that-enters-its-arena ✅ the `drop` of `Cache` allocates in the arena it owns, and the entry of `kill`, which ends one, says what that enters (value ())
// Found by breaking the self-hosted check: without what `note_ended` (puts.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ OUTCOME value ()
effect Lg { tail op log(m: Str) -> Unit;}
effect St { tail op peek() -> &Int; once op step() -> Unit; tail op bump() -> Unit;}
handler L for Lg { tail log(m: Str) {} }
handler Counter[l: Lg, al: Alloc](mut n: Int, z: Int) for St {
    tail peek() { &self.z }
    tail bump() {}
    once step() cont k { let r = resume k(()); l.log("t");}
}
struct P: forget copy {}
struct Cache: destruct { a: Arena, head: Option<Ref[home] P> } drop { let a = self.a; let h = alloc_ref(a, 0);}
pub fn kill<r: region>(c: Cache) -> Unit { destroy c }
fn main[al: Alloc]() -> Unit {
    with l = L { with c = Counter[l, al](1, 0) {} };}
