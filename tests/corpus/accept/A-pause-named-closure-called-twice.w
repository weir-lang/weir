// corpus.md §5.J A-pause-named-closure-called-twice ✅ each call of a closure by name gives it its capability anew: one that pauses through a `strict` handler, itself or by a closure inside it, holds none for the next call
//~ OUTCOME value 4
effect Y { tail op read() -> Int; linear op rest() -> Unit; }
handler Mv for Y shared strict { tail read() { 1 } linear rest() cont k { migrate(); resume k(()) } }
fn main() -> Int {
    with c = Mv {
        let g = fn[y: Y] || -> Int { y.rest(); 1 };
        let o = fn[y: Y] || -> Int { let h = fn[x: Y] || -> Int { x.rest(); 1 }; h[y]() };
        g[c]() +% g[c]() +% o[c]() +% o[c]()
    }
}
