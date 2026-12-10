# Core W counterparts

Weir programs are written in the surface language (`.weir`). The checker judges **Core W**
(`.w`), a small explicit language every surface program elaborates to: each capability is a
written parameter and argument (`fn f[t: Throw](x: Int)`, `f[t](x)`), each drop an explicit
`destroy`, each handler a named item. You do not write Core W to use Weir; you read it to see
exactly what a rule is about (docs/core.md states the rules over it).

The files here are **hand-written** Core W versions of the surface examples one directory up:
the same programs, the same output, written the way the specification's own cases are. They are
not what the compiler produces. To see the real elaboration of a surface program:

```sh
weir elaborate examples/hello.weir
# fn main[Stdout: Stdout]() -> Unit { Stdout.write("Hello, world!\n") }
```

Each file runs like any other program and ends with its output as `//> ` lines:

```sh
weir run examples/core/tour.w
weir explore examples/core/forkjoin.w
```

| file | surface counterpart |
|---|---|
| `tour.w` | `../tour.weir` |
| `fallible.w` | `../fallible.weir` |
| `dlist.w` | `../dlist.weir` |
| `forkjoin.w` | `../forkjoin.weir` |
| `audio.w` | `../audio.weir` |
| `stream.w` | `../stream.weir` |
| `kvd.w` | `../kvd.weir` |
| `bugs.w` | the thirteen programs of `../bugs/`, in one file: `weir check examples/core/bugs.w` lists every rejection |

More Core W, one construct at a time: docs/core-examples.md. Its grammar: docs/syntax.md.
