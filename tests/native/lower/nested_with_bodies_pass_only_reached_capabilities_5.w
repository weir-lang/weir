// A `with` body is passed only the capabilities it can reach, not every one in scope
// (`FnBuilder::prune_caps`), so the IR of `n` nested forwarding handlers grows linearly in `n`
// (it grew as `n²`: 2.39 and 2.71 per doubling from 32 to 64, shared and `tail`), and a body
// still reaches each outer handler it names past the ones of its effect below it.
// Replaces tests/native.rs `nested_with_bodies_pass_only_reached_capabilities`.
effect G { tail op get(x: Int) -> Int; }
handler Base for G { tail get(x: Int) { x } }
handler F1[down: G] for G { tail get(x: Int) { down.get(x +% 1) } }
handler F2[down: G] for G { tail get(x: Int) { down.get(x +% 2) } }
handler F3[down: G] for G { tail get(x: Int) { down.get(x +% 3) } }
handler F4[down: G] for G { tail get(x: Int) { down.get(x +% 4) } }
handler F5[down: G] for G { tail get(x: Int) { down.get(x +% 5) } }
handler F6[down: G] for G { tail get(x: Int) { down.get(x +% 6) } }
handler F7[down: G] for G { tail get(x: Int) { down.get(x +% 7) } }
handler F8[down: G] for G { tail get(x: Int) { down.get(x +% 8) } }
handler F9[down: G] for G { tail get(x: Int) { down.get(x +% 9) } }
handler F10[down: G] for G { tail get(x: Int) { down.get(x +% 10) } }
handler F11[down: G] for G { tail get(x: Int) { down.get(x +% 11) } }
handler F12[down: G] for G { tail get(x: Int) { down.get(x +% 12) } }
handler F13[down: G] for G { tail get(x: Int) { down.get(x +% 13) } }
handler F14[down: G] for G { tail get(x: Int) { down.get(x +% 14) } }
handler F15[down: G] for G { tail get(x: Int) { down.get(x +% 15) } }
handler F16[down: G] for G { tail get(x: Int) { down.get(x +% 16) } }
handler F17[down: G] for G { tail get(x: Int) { down.get(x +% 17) } }
handler F18[down: G] for G { tail get(x: Int) { down.get(x +% 18) } }
handler F19[down: G] for G { tail get(x: Int) { down.get(x +% 19) } }
handler F20[down: G] for G { tail get(x: Int) { down.get(x +% 20) } }
handler F21[down: G] for G { tail get(x: Int) { down.get(x +% 21) } }
handler F22[down: G] for G { tail get(x: Int) { down.get(x +% 22) } }
handler F23[down: G] for G { tail get(x: Int) { down.get(x +% 23) } }
handler F24[down: G] for G { tail get(x: Int) { down.get(x +% 24) } }
handler F25[down: G] for G { tail get(x: Int) { down.get(x +% 25) } }
handler F26[down: G] for G { tail get(x: Int) { down.get(x +% 26) } }
handler F27[down: G] for G { tail get(x: Int) { down.get(x +% 27) } }
handler F28[down: G] for G { tail get(x: Int) { down.get(x +% 28) } }
handler F29[down: G] for G { tail get(x: Int) { down.get(x +% 29) } }
handler F30[down: G] for G { tail get(x: Int) { down.get(x +% 30) } }
handler F31[down: G] for G { tail get(x: Int) { down.get(x +% 31) } }
handler F32[down: G] for G { tail get(x: Int) { down.get(x +% 32) } }
fn main() -> Int { with h0 = Base { with h1 = F1[h0] { with h2 = F2[h1] { with h3 = F3[h2] { with h4 = F4[h3] { with h5 = F5[h4] { with h6 = F6[h5] { with h7 = F7[h6] { with h8 = F8[h7] { with h9 = F9[h8] { with h10 = F10[h9] { with h11 = F11[h10] { with h12 = F12[h11] { with h13 = F13[h12] { with h14 = F14[h13] { with h15 = F15[h14] { with h16 = F16[h15] { with h17 = F17[h16] { with h18 = F18[h17] { with h19 = F19[h18] { with h20 = F20[h19] { with h21 = F21[h20] { with h22 = F22[h21] { with h23 = F23[h22] { with h24 = F24[h23] { with h25 = F25[h24] { with h26 = F26[h25] { with h27 = F27[h26] { with h28 = F28[h27] { with h29 = F29[h28] { with h30 = F30[h29] { with h31 = F31[h30] { with h32 = F32[h31] { h1.get(0) +% h16.get(0) +% h32.get(0) } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } }

//> outcome: value 665
//> trace:
