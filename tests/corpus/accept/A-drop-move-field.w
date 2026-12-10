// corpus.md §5.K.4 A-drop-move-field ✅ R-DropRow Drop glue destroys `self` in place, so it may move a field out


//~ OUTCOME value ()
//~ TRACE outer
struct Inner: forget { n: Int }
struct Outer: destruct { inner: Inner } drop { let i = self.inner; let m = i.n; event("outer") }
fn main() -> Unit { let o = Outer { inner: Inner { n: 1 } }; destroy o }
//| struct Inner: forget { n: Int }
//| struct Outer: destruct { inner: Inner } drop { let i = self.inner; let m = i.n; event("outer") }
//| fn main() -> Unit { let o = Outer { inner: Inner { n: 1 } }; destroy o }
