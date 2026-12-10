effect Poke { tail op poke() -> Int; }
handler HP(mut r: &mut &mut Int) for Poke { tail poke() { 0 } finally { let v = &*self.r; **self.r = 5; let z = **v; } }
fn main() -> Int { let n = 0; let m = &mut n; let x = with c = HP(&mut m) { 0 }; n }
