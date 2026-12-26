// A `with` body is passed only the capabilities it can reach, not every one in scope
// (`FnBuilder::prune_caps`), so the IR of `n` nested forwarding handlers grows linearly in `n`
// (it grew as `n²`: 2.39 and 2.71 per doubling from 32 to 64, shared and `tail`), and a body
// still reaches each outer handler it names past the ones of its effect below it.
// Replaces tests/native.rs `nested_with_bodies_pass_only_reached_capabilities`.
effect G { linear op get(x: Int) -> Int; }
handler Base for G { linear get(x: Int) cont k { resume k(x) } }
handler F1[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 1); resume k(v) } }
handler F2[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 2); resume k(v) } }
handler F3[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 3); resume k(v) } }
handler F4[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 4); resume k(v) } }
handler F5[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 5); resume k(v) } }
handler F6[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 6); resume k(v) } }
handler F7[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 7); resume k(v) } }
handler F8[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 8); resume k(v) } }
handler F9[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 9); resume k(v) } }
handler F10[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 10); resume k(v) } }
handler F11[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 11); resume k(v) } }
handler F12[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 12); resume k(v) } }
handler F13[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 13); resume k(v) } }
handler F14[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 14); resume k(v) } }
handler F15[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 15); resume k(v) } }
handler F16[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 16); resume k(v) } }
handler F17[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 17); resume k(v) } }
handler F18[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 18); resume k(v) } }
handler F19[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 19); resume k(v) } }
handler F20[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 20); resume k(v) } }
handler F21[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 21); resume k(v) } }
handler F22[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 22); resume k(v) } }
handler F23[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 23); resume k(v) } }
handler F24[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 24); resume k(v) } }
handler F25[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 25); resume k(v) } }
handler F26[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 26); resume k(v) } }
handler F27[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 27); resume k(v) } }
handler F28[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 28); resume k(v) } }
handler F29[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 29); resume k(v) } }
handler F30[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 30); resume k(v) } }
handler F31[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 31); resume k(v) } }
handler F32[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 32); resume k(v) } }
handler F33[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 33); resume k(v) } }
handler F34[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 34); resume k(v) } }
handler F35[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 35); resume k(v) } }
handler F36[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 36); resume k(v) } }
handler F37[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 37); resume k(v) } }
handler F38[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 38); resume k(v) } }
handler F39[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 39); resume k(v) } }
handler F40[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 40); resume k(v) } }
handler F41[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 41); resume k(v) } }
handler F42[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 42); resume k(v) } }
handler F43[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 43); resume k(v) } }
handler F44[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 44); resume k(v) } }
handler F45[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 45); resume k(v) } }
handler F46[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 46); resume k(v) } }
handler F47[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 47); resume k(v) } }
handler F48[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 48); resume k(v) } }
handler F49[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 49); resume k(v) } }
handler F50[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 50); resume k(v) } }
handler F51[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 51); resume k(v) } }
handler F52[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 52); resume k(v) } }
handler F53[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 53); resume k(v) } }
handler F54[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 54); resume k(v) } }
handler F55[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 55); resume k(v) } }
handler F56[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 56); resume k(v) } }
handler F57[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 57); resume k(v) } }
handler F58[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 58); resume k(v) } }
handler F59[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 59); resume k(v) } }
handler F60[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 60); resume k(v) } }
handler F61[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 61); resume k(v) } }
handler F62[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 62); resume k(v) } }
handler F63[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 63); resume k(v) } }
handler F64[down: G] for G shared { linear get(x: Int) cont k { let v = down.get(x +% 64); resume k(v) } }
fn main() -> Int { with h0 = Base { with h1 = F1[h0] { with h2 = F2[h1] { with h3 = F3[h2] { with h4 = F4[h3] { with h5 = F5[h4] { with h6 = F6[h5] { with h7 = F7[h6] { with h8 = F8[h7] { with h9 = F9[h8] { with h10 = F10[h9] { with h11 = F11[h10] { with h12 = F12[h11] { with h13 = F13[h12] { with h14 = F14[h13] { with h15 = F15[h14] { with h16 = F16[h15] { with h17 = F17[h16] { with h18 = F18[h17] { with h19 = F19[h18] { with h20 = F20[h19] { with h21 = F21[h20] { with h22 = F22[h21] { with h23 = F23[h22] { with h24 = F24[h23] { with h25 = F25[h24] { with h26 = F26[h25] { with h27 = F27[h26] { with h28 = F28[h27] { with h29 = F29[h28] { with h30 = F30[h29] { with h31 = F31[h30] { with h32 = F32[h31] { with h33 = F33[h32] { with h34 = F34[h33] { with h35 = F35[h34] { with h36 = F36[h35] { with h37 = F37[h36] { with h38 = F38[h37] { with h39 = F39[h38] { with h40 = F40[h39] { with h41 = F41[h40] { with h42 = F42[h41] { with h43 = F43[h42] { with h44 = F44[h43] { with h45 = F45[h44] { with h46 = F46[h45] { with h47 = F47[h46] { with h48 = F48[h47] { with h49 = F49[h48] { with h50 = F50[h49] { with h51 = F51[h50] { with h52 = F52[h51] { with h53 = F53[h52] { with h54 = F54[h53] { with h55 = F55[h54] { with h56 = F56[h55] { with h57 = F57[h56] { with h58 = F58[h57] { with h59 = F59[h58] { with h60 = F60[h59] { with h61 = F61[h60] { with h62 = F62[h61] { with h63 = F63[h62] { with h64 = F64[h63] { h1.get(0) +% h32.get(0) +% h64.get(0) } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } }

//> outcome: value 2609
//> trace:
