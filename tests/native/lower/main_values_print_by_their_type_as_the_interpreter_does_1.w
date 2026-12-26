// How `main`'s value prints when native code shows it by its type (`shown_as`): a struct and a
// boxed struct as `P { .. }`, an enum by its value, `A(..)`.
// Replaces tests/native.rs `main_values_print_by_their_type_as_the_interpreter_does`.
struct P: forget { x: Int }
fn main() -> P { P { x: 3 } }

//> outcome: value P { .. }
//> trace:
