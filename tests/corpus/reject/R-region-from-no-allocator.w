// corpus.md §5.D.1 R-region-from-no-allocator ❌ W-Name: `region g` names a capability that serves no region, so the handler has none to serve
//~ ERROR W-Name @7
//~ UNCHECKED ill-formed
effect G { tail op g() -> Unit; }
handler Hg for G { tail g() { () } }

handler B[up: Alloc, g: G] for Alloc region g {
    tail alloc(l: Layout) { g.g(); up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}

fn main[al: Alloc, fr: Free]() -> Int {
    with g = Hg { with b = B[al, g] { let x = new[b] (1); let n = *x; destroy[b] x; n } }
}
