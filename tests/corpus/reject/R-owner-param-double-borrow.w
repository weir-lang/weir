// corpus.md §5.K.55 R-owner-param-double-borrow ❌ W-Name: a parameter `m: &mut &mut Pool[N]` borrows a borrow of an owner, binds no region, and so its `*m` and `m` name none
// Only a parameter that is or borrows an owner binds its argument's region (R-Home clause 6); A-owner-reborrow-pool-ops's `mm` is a local borrowing a branded borrow (decision 711).
//~ ERROR W-Name @7
//~ ERROR W-Name @8
struct N: forget { v: Int }
fn go(m: &mut &mut Pool[N]) -> Int {
    let g = gen_new(*m, N { v: 5 });
    let h = gen_new(m, N { v: 6 });
    1
}
fn main() -> Int { 1 }
