// corpus.md §5.K.68 R-kernel-store-outside-locals ❌ W-Type, W-Name, R-Store: borrows stored into a field of an `Int` and of a name that is no local
// A store into part of a place lands in local storage only through a root local whose type can hold a borrow, by a field or a borrow it holds (`store_origins`); rooted at an `Int` or at no local at all, the store is outside it (R-Store clause 2), besides the place's own W-Type and W-Name. `KW.check` let a store under an unknown root pass and gave any root local the origins (model gap, decision 2381).
//~ ERROR W-Type @10
//~ ERROR R-Store @10
//~ ERROR W-Name @11
//~ ERROR R-Store @11
fn main() -> Int {
    let a = 1;
    let x = 2;
    x.f = &a;
    y.f = &a;
    0
}
