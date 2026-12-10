// corpus.md §5.S.2 A-loan-state-mut-field-reader ✅ value -5: the neighbours of R-loan-state-mut-field-writer and its `finally` and glue twins: the field handed `&mut self.m` to a callee that only reads through it, directly or two calls down, or to the writer or in a holder once the borrow was read (hole 7690)
// A reader writes nothing behind the field's `&mut`, and a borrow read before the write is not used after it. The `shared` twin (`get2(&mut self.m)` under a `shared` receiver) is W-Type since decision 7711: `&mut` of a `shared` receiver's state that reaches an `&mut` is rejected (K1′, R-handle-mut-shared-recv-callee-reader).
struct Hd: forget { m: &mut &mut Int }
fn get(m: &mut &mut Int) -> Int { **m }
fn get2(m: &mut &mut Int) -> Int { get(m) }
fn rh(h: Hd) -> Int { get(h.m) }
fn set(m: &mut &mut Int) -> Unit { **m = 5 }
fn get3(m: &mut &mut &mut Int) -> Int { ***m }
effect Poke { tail op poke() -> Int; }
handler HM(mut m: &mut Int) for Poke {
    tail poke() {
        let s = &*self.m;
        let a = get(&mut self.m);
        let r = *s;
        set(&mut self.m);
        let b = rh(Hd { m: &mut self.m });
        r -% a -% b
    }
}
handler HF(mut m: &mut &mut Int) for Poke {
    tail poke() { 0 }
    finally {
        let s = &**self.m;
        let a = get3(&mut self.m);
        let v = *s -% a;
    }
}
struct SG: destruct { m: &mut Int } drop {
    let s = &*self.m;
    let a = get2(&mut self.m);
    let r = *s;
    let b = rh(Hd { m: &mut self.m });
    let v = r -% a -% b;
}
fn main() -> Int {
    let n = 0;
    let v = with c = HM(&mut n) { c.poke() };
    let p = &mut n;
    let x = with c = HF(&mut p) { c.poke() };
    let g = SG { m: &mut n };
    destroy g;
    v +% x
}
