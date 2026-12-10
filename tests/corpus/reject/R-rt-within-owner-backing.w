// corpus.md §5.E R-rt-within-owner-backing ❌ R-BoundSupply: `within realtime` blocks allocate through an arena and a pool made outside them over the root `Alloc`
// A `within` block is checked as a limited local call (R-Residual clause 6): it uses no capability from outside, but it runs the backing of each owner it allocates through (`new[a.alloc]`, `gen_new`), whose atom and clause row it never charges, so each is held to the limit (R-BoundSupply clause 7, decision 5861).
//~ ERROR R-BoundSupply @9
//~ ERROR R-BoundSupply @11
//~ UNCHECKED violation effect-row
struct Voice: destruct { pitch: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let x = with a { within realtime { let v = new[a.alloc] Voice { pitch: 440 }; let t = v.pitch; destroy v; t } };
    let p = pool[al]();
    let y = within realtime { let g = gen_new(p, 1); 1 };
    destroy p;
    x +% y
}
//| fn main() -> Int with Alloc {
//|     let a = arena();
//|     let x = with a { within realtime { let v = new Voice { pitch: 440 }; v.pitch } };
//|     let p = pool();
//|     let y = within realtime { let g = gen_new(p, 1); 1 };
//|     x +% y
//| }
