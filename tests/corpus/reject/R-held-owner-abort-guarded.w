// corpus.md §5.K.4 R-held-owner-abort-guarded ❌ R-Bound: a slot declared inside a guarded block holds an owner whose backing an abort ends before the block, so the block's end on the way to its guard releases it through what is gone
// The abort crosses `b`'s `with`, then ends the block and runs the guard: the check asked an owner's release what it depends on only for the locals left after the last guard (decision 16575). By a raise, a `cancel`, in an inner guard, and by the order two locals of the block end in. A-held-owner-abort-guarded has the neighbours.
//~ ERROR R-Bound @56
//~ ERROR R-Bound @57
//~ ERROR R-Bound @58
//~ ERROR R-Bound @59
//~ UNCHECKED violation region-liveness
// --- shared setup ---
struct Q: forget copy { x: Int }
struct Op: forget { a: Arena, n: Int }
effect Ex { raise op boom() -> !; }
handler Catch for Ex { raise boom() { 7 } }
effect St { once op stop() -> Unit; }
handler Can for St { once stop() cont k { cancel k; 5 } }
handler Up[up: Alloc](mut n: Int) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { self.n = self.n +% 1; up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn mk[b: Alloc]() -> Arena { let a = arena[b](); let r = alloc_ref(a, Q { x: 1 }); a }
fn raised[al: Alloc, c: Ex]() -> Int {
    {
        let h = Op { a: mk[al](), n: 1 };
        with b = Up[al](0) { h = Op { a: mk[b](), n: 1 }; if coin() { c.boom() } else { () }; h = Op { a: mk[al](), n: 1 } };
        2
    } on_abort { () }
}
fn cancelled[al: Alloc, c: St]() -> Int {
    {
        let h = Op { a: mk[al](), n: 1 };
        with b = Up[al](0) { h = Op { a: mk[b](), n: 1 }; if coin() { c.stop() } else { () }; h = Op { a: mk[al](), n: 1 } };
        2
    } on_abort { () }
}
fn inner[al: Alloc, c: Ex]() -> Int {
    {
        let v = {
            let h = Op { a: mk[al](), n: 1 };
            with b = Up[al](0) { h = Op { a: mk[b](), n: 1 }; if coin() { c.boom() } else { () }; h = Op { a: mk[al](), n: 1 } };
            2
        } on_abort { () };
        v +% 1
    } on_abort { () }
}
fn order[al: Alloc, c: Ex]() -> Int {
    {
        let k = None<Arena>();
        let a = arena[al]();
        with a { let b = arena[a.alloc](); let r = alloc_ref(b, Q { x: 1 }); k = Some<Arena>(b) };
        if coin() { c.boom() } else { () };
        k = None<Arena>();
        2
    } on_abort { () }
}
fn main[al: Alloc]() -> Int {
    let v1 = with c = Catch { raised[al, c]() };
    let v2 = with c = Can { cancelled[al, c]() };
    let v3 = with c = Catch { inner[al, c]() };
    let v4 = with c = Catch { order[al, c]() };
    v1 +% v2 +% v3 +% v4
}
