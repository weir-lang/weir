// corpus.md §5.V A-generic-effect-homed-default ✅ R-DropRow
// An effect type parameter with a default (`effect Sink<T = RefBox>`) equates `Sink` with `Sink<RefBox[_]>`: `Checker::fill_ty_with` fills the default's unwritten home with `_`, and the interpreter's `effect_key_of` fills default type arguments so a destructor declaring `drop[s: Sink<Int>]` resolves `Sink<Int>` even when a `Sink` (i.e. `Sink<RefBox>`) handler is closer in scope.
//~ OUTCOME value 7
//~ TRACE int-sink
struct P: forget { x: Int }
struct RefBox: forget copy { r: Ref[home] P }
effect Sink<T = RefBox> { tail op put(n: Int) -> Int; }
struct GInt: destruct { n: Int } drop[s: Sink<Int>] { let n = s.put(self.n); () }
struct GDef: destruct { n: Int } drop[s: Sink] { let n = s.put(self.n); () }
handler HInt for Sink<Int> {
    tail put(n: Int) { event("int-sink"); n }
}
handler HRef for Sink {
    tail put(n: Int) { event("default-sink"); n }
}
fn send[s: Sink](v: RefBox) -> Int { s.put(v.r.x) }
fn main[alloc: Alloc]() -> Int {
    let a = arena[alloc]();
    let r = alloc_ref(a, P { x: 7 });
    let rb = RefBox { r: r };
    with si = HInt {
        with sr = HRef {
            let gi = GInt { n: 1 };
            destroy gi;
            rb.r.x
        }
    }
}
