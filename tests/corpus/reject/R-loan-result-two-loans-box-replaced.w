// corpus.md §5.S.2 R-loan-result-two-loans-box-replaced ❌ R-Loan: `get(&mut q, &d)` returns `&***p` from `p: &mut &mut Box[heap] Int`; `replace(q, …)` frees what the result reads
// The result holds two top loans, so its own loan refines the exclusive one (`result_sources`' several-loans branch, decision 7354) and the call writing through `q` ends it. Pins that branch: the stub run of decision 7805's prototype deleted it with no corpus case moving, and this program then ran to a use after free.
//~ ERROR R-Loan @6
//~ UNCHECKED violation object-liveness
fn get(p: &mut &mut Box[heap] Int, d: &Int) -> &Int { if *d == 0 { &***p } else { d } }
fn main[al: Alloc]() -> Int { let e = new[al] (4); let d = 0; let q = &mut e; let r = get(&mut q, &d); let o = replace(q, new[al] (5)); destroy[al] o; let v = *r; destroy[al] e; v }
