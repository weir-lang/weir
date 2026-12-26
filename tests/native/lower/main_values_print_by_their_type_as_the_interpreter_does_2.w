// How `main`'s value prints when native code shows it by its type (`shown_as`): a struct and a
// boxed struct as `P { .. }`, an enum by its value, `A(..)`.
// Replaces tests/native.rs `main_values_print_by_their_type_as_the_interpreter_does`.
enum E: forget { A(Int), B }
fn main() -> E { A(3) }

//> outcome: value A(..)
//> trace:
