// corpus.md §5.K.200 A-abort-forgets-ended-locals ✅ R-OverflowFact: an abort to a `with` forgets the facts naming the locals it ends (decision 5017), so they crowd no term past the relation cap: `x <= z` holds past the `with` and `sub_proved(z, x)` is accepted
// The body binds 63 locals equal to `x`, each related to `x` and to the others, then may abort to the `with`. The abort path brings the facts at the abort but those naming the 63 locals; the join with the normal path keeps only what both know, so after the `with` `x` relates to nothing but `z`. Kept, the 63 dead locals and `z` would take `x` past `RELATED_CAP` (64) at `x <= z`, which keeps then only its bounds against `0`. Value 20.
// (decision 5095; kills `src/check/facts.rs:895:9: replace Facts::retain_within with ()`, as of 7ff68178, under which `sub_proved` was R-OverflowFact)
//~ OUTCOME value 20
handler Catch for Throw { raise throw(m: Str) { () } }
fn maybe[t: Throw]() -> Unit { t.throw("x") }
fn f(x: u8, z: u8) -> u8 {
    with c = Catch {
        let y0 = x; let y1 = x; let y2 = x; let y3 = x; let y4 = x; let y5 = x; let y6 = x; let y7 = x; let y8 = x;
        let y9 = x; let y10 = x; let y11 = x; let y12 = x; let y13 = x; let y14 = x; let y15 = x; let y16 = x; let y17 = x;
        let y18 = x; let y19 = x; let y20 = x; let y21 = x; let y22 = x; let y23 = x; let y24 = x; let y25 = x; let y26 = x;
        let y27 = x; let y28 = x; let y29 = x; let y30 = x; let y31 = x; let y32 = x; let y33 = x; let y34 = x; let y35 = x;
        let y36 = x; let y37 = x; let y38 = x; let y39 = x; let y40 = x; let y41 = x; let y42 = x; let y43 = x; let y44 = x;
        let y45 = x; let y46 = x; let y47 = x; let y48 = x; let y49 = x; let y50 = x; let y51 = x; let y52 = x; let y53 = x;
        let y54 = x; let y55 = x; let y56 = x; let y57 = x; let y58 = x; let y59 = x; let y60 = x; let y61 = x; let y62 = x;
        maybe[c]()
    };
    if x <= z { sub_proved(z, x) } else { 0u8 }
}
fn main() -> u8 { f(10u8, 30u8) }
