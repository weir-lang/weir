// corpus.md §5.K.208 R-loan-abort-that-goes-to-a-guard-with-the-loan ❌ R-Loan, R-OnAbort: `v3` holds a loan of `v1` over a write to `v1`; only a call after the write, in another `with`, may abort to the guard that reads `v3`
// Found by breaking the self-hosted check: with a mutant of `Trace::aborted_to` (origin.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Loan @15
//~ ERROR R-OnAbort @15
//~ UNCHECKED violation cleanup-escape
struct W: forget { a: Int, b: Int }
handler Catch for Throw { raise throw(m: Str) { 0} }
fn may[t: Throw](k: Int) -> Int { if k < 3 { t.throw("no") } else { 0} }
fn main() -> Int {
    let v1 = W { a: 1, b: 2 };
    let v2 = W { a: 3, b: 4 };
    let s = 0;
    let v3 = &v1;
    s = s +% with c4 = Catch { v1.b = v1.b;  may[c4]( 0)  on_abort {} };
    s = s +% with c8 = Catch {  may[c8]( 0)  on_abort { v2.b = may[c8]((*v3).b);} }; 0}
