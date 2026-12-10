// corpus.md §5.W A-panic-site-caught-and-checked ✅ R-PanicSite
// Trapping built-ins (`add[p]`, `div[p]`, `unwrap[p]`, `expect[p]`) perform `panic` on the named capability, so a catching `Panic` handler handles overflow, zero divisor and `None`; `checked_*` and `saturating_*` perform nothing.
//~ OUTCOME value 255
//~ TRACE overflow, integer overflow, div0, division by zero, none, integer overflow
handler CatchPanic for Panic {
    raise panic(m: Str) { event(m); 0u8 }
}
handler CatchI8 for Panic {
    raise panic(m: Str) { event(m); 0i8 }
}
fn main[pn: Panic]() -> u8 {
    let a = with p = CatchPanic { event("overflow"); add[p](250u8, 10u8) };
    let b = with p = CatchPanic { event("div0"); div[p](10u8, a) };
    let c = with p = CatchPanic { expect<u8>[p](checked_add(250u8, 10u8), "none") };
    let min_i8 = sat<i16, i8>(0i16 -% 128i16);
    let neg1 = sat<i16, i8>(0i16 -% 1i16);
    let mdiv = with p = CatchI8 { div[p](min_i8, neg1) };
    let u_mdiv = wrap<i8, u8>(mdiv);
    let sub_opt: Option<u8> = checked_sub(10, 3);
    let d = unwrap<u8>[pn](sub_opt);
    let m = unwrap<u8>[pn](checked_mul(d, 2));
    let q = unwrap<u8>[pn](checked_div(m, 4u8));
    let r = unwrap<u8>[pn](checked_rem(m, 4u8));
    let s1 = saturating_sub(r, 10u8);
    let s2 = saturating_mul(q, 100u8);
    let e = saturating_add(250u8, d);
    let ok = if s1 < s2 { sub[pn](mul[pn](q, 3u8), div[pn](rem[pn](11u8, 4u8), 3u8)) } else { 0u8 };
    b +% c +% u_mdiv +% (e -% (ok -% 8u8))
}
