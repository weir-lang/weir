// corpus.md §5.K.1 R-let-region-own-escape ❌ R-Escape: R-let-region-erase with the local annotated in its own arena: `let a: Box[s] Ast` carried out of the block that releases `s`
// Decision 12871 (review of decision 12709). The annotation names the region the box lies in, so `region-identity` stays silent and R-Escape sees the box leave `s`'s block; unchecked, the run releases `s` while the box is live (region-liveness monitor).
//~ ERROR R-Escape @7
//~ UNCHECKED violation region-liveness
struct Ast: forget { n: Int }
fn main[al: Alloc]() -> Int {
    let b = { let s = arena[al](); let a: Box[s] Ast = with s { new[s.alloc] Ast { n: 1 } }; a };
    let n = b.n;
    destroy b;
    n
}
