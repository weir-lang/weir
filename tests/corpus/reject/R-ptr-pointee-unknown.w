// corpus.md §5.M.1 R-ptr-pointee-unknown ❌ W-Name, W-TypeArity
// A raw pointer's pointee is a written type like any other: `Ptr[heap] Foo` names an unknown type and `Ptr[heap] Option` gives `Option` no argument. Both signatures were accepted, and a call then met `Ptr[heap] Foo` as a type mismatch.
//~ ERROR W-Name @5
//~ ERROR W-TypeArity @6
fn f(p: Ptr[heap] Foo) -> Int { 0 }
fn g(q: Ptr[heap] Option) -> Int { 0 }
fn main() -> Int { 0 }
