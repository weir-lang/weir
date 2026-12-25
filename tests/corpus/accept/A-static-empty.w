// corpus.md §5.V A-static-empty ✅ W-Static clause 3: each `static` has an address of its own, one whose type has no size too
// An empty array laid out as no byte would share the address of the `static` after it in the binary, and not in the interpreter (KeepsAdversary).
//~ OUTCOME value 33
struct Empty: forget copy {}
static a: Array[0] Int;
static b: Array[0] Int;
static c: Int;
static u: Unit;
static v: Unit;
static e: Empty;
static thread t: Unit;
static thread w: Unit;
fn ne(x: usize, y: usize) -> Int { if x == y { 0 } else { 1 } }
fn main() -> Int {
    let n = ne(ptr_addr(a()), ptr_addr(b())) +% ne(ptr_addr(a()), ptr_addr(c())) +% ne(ptr_addr(b()), ptr_addr(c()));
    let m = ne(ptr_addr(u()), ptr_addr(v())) +% ne(ptr_addr(v()), ptr_addr(e())) +% ne(ptr_addr(t()), ptr_addr(w()));
    n *% 10 +% m
}
