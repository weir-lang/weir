// corpus.md §5.T R-shape-canon-other-param-second-lender ❌ R-Escape: R-ShapeStable clause 12, two parameters each lent out of by another's `canon` bound (`T` by `K`'s, `U` by `J`'s); `kid` lends out of an element of its `&Buf<U>` through `J`, and the tie the call takes is noted naming `J`
// The note names the lender of the parameter the argument's declared type mentions, `J` lending `U`, not the first lender (review ReviewCanon n01; decision 13050); its text is pinned in tests/cli.rs.
//~ ERROR R-Escape @28
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref as buf_ref};
struct Tn: forget { k: Int }
struct Un: forget { u: Int }
struct Kz: forget { z: Int }
struct Jz: forget { z: Int }
effect KRef2<Self_, A> { tail op k_ref(__self: &Self_, a: &A) -> &{a} Int; }
handler KRefKz for KRef2<Kz, Tn> shared { tail k_ref(__self: &Kz, a: &Tn) { &a.k } }
canon KRef2<Kz, Tn> = KRefKz;
handler KRefJz for KRef2<Jz, Un> shared { tail k_ref(__self: &Jz, a: &Un) { &a.u } }
canon KRef2<Jz, Un> = KRefJz;
fn kid<T: owned, U: owned, K: canon(KRef2<T>), J: canon(KRef2<U>)>(kk: &K, jj: &J, ys: &Buf<U>, i: usize) -> &{ys[i]} Int requires i < ys.len {
    with j = canon KRef2<J, U> { j.k_ref(jj, buf_ref<U>(ys, i)) }
}
fn main[a: Alloc, f: Free]() -> Int {
    let kz = Kz { z: 0 };
    let jz = Jz { z: 0 };
    let ys = buf_with_capacity<Un>[a](1usize);
    buf_push<Un>[a](&mut ys, Un { u: 1 });
    let n = if 0usize < ys.len {
        let r = kid<Tn, Un, Kz, Jz>(&kz, &jz, &ys, 0usize);
        buf_push<Un>[a](&mut ys, Un { u: 3 });
        buf_push<Un>[a](&mut ys, Un { u: 4 });
        buf_push<Un>[a](&mut ys, Un { u: 5 });
        *r
    } else { 0 };
    destroy[f] ys;
    n
}
