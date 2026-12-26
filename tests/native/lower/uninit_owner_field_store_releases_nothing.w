// Decision 3002: a store into an owner field of a local declared `uninit` releases nothing (R-Init,
// decision 704: there is no old value), so the local starts zeroed, as a moved-out place is.
// Replaces tests/native.rs `uninit_owner_field_store_releases_nothing`.
struct Two: forget { a: Arena, b: Arena }
fn main[al: Alloc]() -> Int {
    let i = 0;
    loop {
        if i == 3 { break i } else { () };
        let h: Two = uninit;
        h.a = arena[al]();
        h.b = arena[al]();
        i = i +% 1;
        forget h;
    }
}

//> outcome: value 3
//> trace:
