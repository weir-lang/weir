# Two packages and a ceiling

A package is a directory with a `weir.pkg`. `geometry/` is a library; `shop/` is an application
that depends on it:

```
package shop
dep geo path ../geometry with { Panic }
```

`geo` is `shop`'s own name for the dependency (`use geo::area::{square};`). `with { Panic }` is a
*ceiling*: every effect the dependency's `pub` functions may take. `geometry` may panic (an
overflow) and may do nothing else: it cannot allocate, read a file or open a socket, in this
version or the next, without `shop`'s manifest saying so.

```sh
weir run examples/pkg/shop/main.weir        # floor area: 26
```

`geometry/area.iface` is the library's committed interface: what each `pub fn` takes and may do,
written by `weir interface --bless` and checked on every `weir check`. The ceiling is checked
against it, so a dependency's upgrade shows as a diff of that file.

## Break it

Let `square` allocate. In `geometry/area.weir`:

```weir
pub fn square(side: Int) -> Int with Panic, Alloc {
    let _scratch = rc(side);
    side * side
}
```

Commit the new interface, as the library's author would
(`weir interface --bless examples/pkg/geometry/area.weir`), then check the application
(`weir check examples/pkg/shop/main.weir`):

```text
error[R-Ceiling]: `geometry::area::square` takes `Alloc`, outside the ceiling `with { Panic }` that
                  `examples/pkg/shop/weir.pkg` gives dependency `geo`
 --> examples/pkg/shop/../geometry/area.weir:5:1
  |
5 | pub fn square(side: Int) -> Int with Panic, Alloc {
  | ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
...
8 | }
  | ^
note: the ceiling of dependency `geo`: widen it here, or narrow the dependency
 --> examples/pkg/shop/weir.pkg:2:1
```

`shop` did not change, and its own code would still check: `main` has `Alloc` to give. The
manifest is what refuses. Widening the line to `with { Panic, Alloc }` is a reviewed, one-line
decision; tutorial lesson 18 ("Modules and packages") has the rest (git dependencies, the lockfile, `unsafe`).
