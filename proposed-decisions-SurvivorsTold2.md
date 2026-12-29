# Proposed decisions: SurvivorsTold2 (round r16610)

range: 17042-17044

## Decisions

17042. *R-Store clause 19: a value moved or copied out of a parameter's storage holds what that storage held, no borrow of it (src/check/block.rs `past_borrow`, `stores_values_only`, src/check/units/bodies.rs, src/check/calls.rs, src/check/units/declared.rs; R-loan-value-type-parameter-stored-by-an-op, R-loan-closure-stores-in-a-buffer, tests/cases/ordinary; hole family `value_comes_out`).* Corrects 16978 and 16983, which took `replace(o, v)` and `*o` in `fn f<T>(o: &mut T, v: T) -> T` for borrows of `o`: 54 of a reviewer's 332 ordinary programs were refused, `take`, `replace`, `copied` and `HashMap::insert` among them. Root cause: a stand-in for what `o` points to was one origin for the borrow and for the values behind it. A parameter's own borrow now carries a mark (`LocalKind::Lent`). A value of a type parameter read through it drops the mark, unless storage that can hold such a value was given one; the result borrows the parameters whose mark it reaches. A callee puts a lent borrow in a `T` only where an op or a callback of its own could. The line `result holds a borrow of` is asked of `Option<&T>` by value too. One of the 332 stays refused, rightly: a closure stores in a buffer still to be dropped.

17043. *R-Store clause 18: a store under a lock past a payload that is an `&mut`, or in the mutex of an `Rc` handed to a callee that locks it, lands in the storage the mutex holds (hole, found by review; src/check/calls.rs `payload_store`, `write_back_owned`; R-loan-lock-stores-past-an-rc-or-mut, A-loan-lock-reads-past-an-rc-or-mut; hole family `lock_stores_past`).* `k.with_lock(|h| put(&mut **h))` over `mutex(&mut g)`, and `lk(&*k)` over `rc(mutex(g))`, stored a borrow outside the mutex and told no one. Root causes, two: an `&mut` payload was taken for one pointer, whose only part is itself; and the caller of a function that locks looked for the storage along the operand's place, which stops at the `Rc`. The payload's parts are now those of what it points to, and each mutex an argument reaches is told as the code that locks it here tells it.

17044. *Right programs are a suite: 187 ordinary programs in 13 themes, each with its value (tests/cases/ordinary, tests/cases.rs; tests/cases/ordinary).* The corpus asks of each rule what it refuses and its nearest neighbours, so 16983 passed every gate and refused what people write. `just quick` and the gate in Weir both read tests/cases; a verdict that moves there is told as "an ordinary program is refused". Such a case is never moved to follow the checker: it is taken out only with a decision that says why the program is wrong.

## For the integrator

### Backlog

- *A callee that only reads under its lock counts as one that stores* (decision 17043): `fn lr(k: &Mutex<G>)` that reads `**h.a` leaves the caller's storage holding the payload's other borrow, for a plain mutex before this round and an `Rc`'s now, since `stores in` speaks only of an `&mut` parameter (16983). Smallest next step: publish the line for an `&Mutex` parameter, as 17041 does for `writes through`.
- *Two fields lent through a pair cannot be swapped* (decision 17042): `let (x, y) = (&mut p.a, &mut p.b); swap(x, y)` is R-Loan, "which the use of the scrutinee of the `match` ended", before this round too. Smallest next step: ask why the pattern's reborrow of the first element ends at the second's.

### Known issues

none.

### Facts dug for

- 17042: `result holds a borrow of …` is also asked of a by-value parameter whose type parameters all lie behind borrows (`Option<&T>`); `Option::copied` and `cloned` gained `of nothing`. The self-hosted loans must print and read the same.
- R-owner-generic-replace-nested-mut is back at the W-Type alone it had before 16978.
- The numbers 17042–17044 were readonly's; that stream needs new ones.

### Rules that bit

none.

### Warts met

- A generator family whose template does not parse passes every gate: `value_comes_out` was "refused elsewhere" in 8 draws of 8 until its line in the summary was read. A family with no accepted and no own-rule draw should fail the run.
