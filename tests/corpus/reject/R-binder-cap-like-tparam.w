// corpus.md §5.V R-binder-cap-like-tparam ❌ W-Name A handler's capability parameter spelled like its type parameter: values, capabilities and type parameters are three namespaces no name of one unit spans (decision 271; W-Name clause 5)
// Under decision 271 the interpreter's one environment held type parameters beside capabilities, so `T.use_it` found the type and the unchecked run was ill-formed. Since decision 3854 a name the interpreter reads as a value or capability never finds a type parameter, so the unchecked run resolves `T.use_it` to the capability, as the checker does, and ends value 0 with trace `seven`; the ban stays W-Name's, each name of a unit in one namespace.
//~ ERROR W-Name @14
//~ UNCHECKED outcome
effect Use<T: forget copy> {
    tail op use_it(v: T) -> Unit;
}
handler Show for Use<Int> {
    tail use_it(v: Int) { event("seven") }
}
effect Rd {
    tail op read() -> Int;
}
handler Keep<T: forget copy>[T: Use<T>](v: T) for Rd {
    tail read() { 0 }
    finally { T.use_it(self.v) }
}
fn main() -> Int { with u = Show { with h = Keep<Int>[u](7) { 0 } } }
