// corpus.md §5.D.1 A-region-param-result-only-with-field ✅ R-Home clause 6: a handler's field is expected in the region its capability fixed, so a result-only region parameter's call (`nul()`) or a literal (`Null`) given for it takes that region, as at a call's parameter; a region parameter nothing fixes is the installer's ambient region (decisions 10780, 10800)
// `Keep`'s `r` is fixed to arena `s` by `s.free`; before decision 10800 a `with` typed its field arguments in `Keep`'s own terms, so each was homed in `main`'s `heap` and R-Home against `s`. `Opt`'s `q` is `heap`, never `main`'s arena spelled `q`, destroyed before. Value 1 + 1 + 4 = 6.
//~ OUTCOME value 6
enum Val: destruct { Null, Num(Int), Boxed(Box[home] Int) }
fn score<r: region>(v: &Val[r]) -> Int {
    match &*v { Null => 1, Num(n) => *n, Boxed(b) => **b }
}
fn nul<r: region>() -> Val[r] { Null }
effect Get { tail op get() -> Int; }
handler Keep<r: region>[f: Free[r]](v: Val[r]) for Get {
    tail get() { score(&self.v) }
    finally { let v = self.v; destroy[f] v }
}
handler Opt<q: region>(o: Option<Ref[q] Int>) for Get {
    tail get() { match &self.o { Some(x) => **x, None => 4 } }
}
fn nothing<q: region>() -> Option<Ref[q] Int> { None<Ref[q] Int>() }
fn main[al: Alloc]() -> Int {
    let s = arena[al]();
    let a = with k = Keep[s.free](nul()) { k.get() };
    let b = with k = Keep[s.free](Null) { k.get() };
    let q = arena[al]();
    destroy q;
    let c = with k = Opt(nothing()) { k.get() };
    a +% b +% c
}
//| with s { with Keep(nul()) { Get.get() } }
