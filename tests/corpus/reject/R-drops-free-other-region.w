// corpus.md §5.K.49 R-drops-free-other-region ❌ R-DropRow: a `drops` bound's `Free` of one region does not free storage in another
// (kills `src/check/mod.rs:1128:33: replace && with || in Checker<'p>::destroyable_by`) `wrong` hands `drop_free` a `Free[s]` for `U = Box[r] P`, whose storage is in `r`: only a capability that both frees and serves `r` reclaims it, so `right`'s `Free[r]` does. The mutant lets any `Free` serve every region. Static only.
//~ ERROR R-DropRow @6
struct P: forget { x: Int }
fn drop_free<U: drops {f}>[f: Free](x: U) -> Unit { destroy[f] x }
fn wrong<r: region, s: region>[f: Free[s]](b: Box[r] P) -> Unit { drop_free<Box[r] P>[f](b) }
fn right<r: region>[f: Free[r]](b: Box[r] P) -> Unit { drop_free<Box[r] P>[f](b) }
fn main() -> Unit { () }
