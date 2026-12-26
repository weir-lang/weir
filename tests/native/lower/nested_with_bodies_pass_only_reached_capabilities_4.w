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
fn main() -> Int { with h0 = Base { with h1 = F1[h0] { with h2 = F2[h1] { with h3 = F3[h2] { with h4 = F4[h3] { with h5 = F5[h4] { with h6 = F6[h5] { with h7 = F7[h6] { with h8 = F8[h7] { with h9 = F9[h8] { with h10 = F10[h9] { with h11 = F11[h10] { with h12 = F12[h11] { h1.get(0) +% h6.get(0) +% h12.get(0) } } } } } } } } } } } } } }

//> outcome: value 100
//> trace:
