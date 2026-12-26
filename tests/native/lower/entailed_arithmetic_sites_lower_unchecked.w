// Each `[p]` arithmetic form with a proved form (`add`, `sub`, `div`, `rem`, `shl`, `shr`) is
// computed unchecked where its facts entail its check (core.md §1.3): `ops`'s guards entail all
// six, so its unoptimised IR calls nothing and tests no overflow; without them every site keeps
// its check.
// Replaces tests/native.rs `entailed_arithmetic_sites_lower_unchecked`.
fn ops[p: Panic](x: u32, k: u32) -> u32 {
    if x < 100u32 { if x >= 1u32 { if k >= 1u32 { if k < 8u32 { add[p](x, 1u32) +% sub[p](x, 1u32) +% div[p](x, k) +% rem[p](x, k) +% shl[p](x, k) +% shr[p](x, k) } else { 0u32 } } else { 0u32 } } else { 0u32 } } else { 0u32 }
}
fn main[f: Fatal]() -> u32 {
    with p = PanicIsFatal[f] {
        let x = if coin() { 7u32 } else { 200u32 };
        ops[p](x, 3u32)
    }
}

//> outcome: value 0
//> trace:
