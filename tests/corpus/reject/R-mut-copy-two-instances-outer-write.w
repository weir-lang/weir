// corpus.md §5.S.7 R-mut-copy-two-instances-outer-write ❌ R-HandOut, R-Loan: two instances built on copies of one `&mut r`; the outer one's clause writes through its copy while the inner one's `p = a.peek()` lives (the second witness of decision 7810) (decision 7940)
// Each constructor argument is the reborrow `&mut *r`: the inner copy ends nothing of the outer one's at construction (both reserved as operands, then the inner one ends the outer's overlapping loan when activated), so `y.wait()`, a use of the outer instance, uses an ended loan. Before decision 7940 both states held `r`'s one loan and each instance was checked as its only holder.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
effect Y { linear op wait() -> Unit; }
handler HY(mut q: &mut Int) for Y { linear wait() cont k { *self.q = 5; resume k(()) } }
fn main() -> Int { let n = 1; let r = &mut n; with y = HY(r) { with a = HS(r) { let p = a.peek(); y.wait(); *p } } }
