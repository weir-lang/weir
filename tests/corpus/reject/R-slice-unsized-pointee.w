// corpus.md §5.K.208 R-slice-unsized-pointee ❌ W-Type: no built-in type is of `Slice u8`: a box, a pointer, a handle, a count, a cell, an array, a slice, or what code takes or answers

// A parameter matched against a part of one of these types is given a sized type too (R-Canon clause 1, decision 17705).
// --- case ---
//~ ERROR W-Type @21
//~ ERROR W-Type @22
//~ ERROR W-Type @23
//~ ERROR W-Type @24
//~ ERROR W-Type @25
//~ ERROR W-Type @26
//~ ERROR W-Type @27
//~ ERROR W-Type @28
//~ ERROR W-Type @29
//~ ERROR W-Type @30
//~ ERROR W-Type @31
//~ ERROR W-Type @32
//~ ERROR W-Type @33
//~ ERROR W-Type @34
//~ ERROR W-Type @35
//~ ERROR W-Type @36
fn a_box(x: &Box[_] Slice u8) -> Int { 1 }
fn a_pointer(x: Ptr[heap] Slice u8) -> Int { 1 }
fn a_ref(x: Ref[heap] Slice u8) -> Int { 1 }
fn a_gen(x: Gen[heap] Slice u8) -> Int { 1 }
fn an_rc(x: &Rc[_] Slice u8) -> Int { 1 }
fn an_arc(x: &Arc[_] Slice u8) -> Int { 1 }
fn a_mutex(x: &Mutex[Slice u8]) -> Int { 1 }
fn an_atomic(x: &Atomic[Slice u8]) -> Int { 1 }
fn an_array(x: &Array[2] Slice u8) -> Int { 1 }
fn a_slice(x: &Slice Slice u8) -> Int { 1 }
fn a_callback(g: fn(Slice u8) -> Int) -> Int { 1 }
fn a_callback_s_answer(g: fn(Int) -> Slice u8) -> Int { 1 }
fn a_dyn(g: &Box[_] dyn fn(Slice u8) -> Int) -> Int { 1 }
struct AField: forget { b: Slice u8 }
effect AnOp { tail op takes(x: Slice u8) -> Int; }
effect AnAnswer { tail op gives(x: Int) -> Slice u8; }
fn main() -> Int { 0 }
