# Module `geo::shapes`

Shapes on a grid and their areas.

[`area`](#fn.area) measures a [`Shape`](#enum.Shape); [`Count`](#handler.Count) counts what a [`Log`](#effect.Log) writes.

Source: `shapes.weir`; committed interface: `shapes.iface`. [Index](index.md)

- struct [`Point`](#struct.Point): A point on the grid.
- enum [`Shape`](#enum.Shape): What can be drawn.
- enum [`ShapeError`](#enum.ShapeError): Why a shape cannot be drawn; `?` on a `Result<_, Int>` wraps the `Int` by `Side`.
- effect [`Log`](#effect.Log): Lines a program writes.
- fn [`area`](#fn.area): The area of `s`, rounded down, in the units of its size.
- fn [`points`](#fn.points): A [`Buf`](std/std.buf.md#struct.Buf) of `n` points at the origin.
- handler [`Count`](#handler.Count): Counts the lines of a [`Log`](#effect.Log); `fail` ends the `with` with its code.
- trait [`Rank`](#trait.Rank): How two values compare.
- fn [`perimeter`](#fn.perimeter): The perimeter of a square of side `a`; not blessed into `shapes.iface` yet.

<a id="struct.Point"></a>

## struct `Point`

```weir
pub struct Point: copy {
    pub x: Int,
    /* private fields */
}
```

A point on the grid.

Fields:

- <a id="field.Point.x"></a>`pub x: Int`: Across, in [meters](geo.units.len.md#fn.meters).

<a id="impl.Point"></a>

### `impl Point`

<a id="method.Point.origin"></a>

#### method `origin`

```weir
pub fn origin() -> Point
```

The origin, `(0, 0)`.

Committed interface (`shapes.iface`): the signature alone.

<a id="enum.Shape"></a>

## enum `Shape`

```weir
pub enum Shape: copy {
    Circle(Int),
    Square(Int),
}
```

What can be drawn.

Variants:

- <a id="variant.Shape.Circle"></a>`Circle(Int)`: A circle of radius `r`.
- <a id="variant.Shape.Square"></a>`Square(Int)`

<a id="enum.ShapeError"></a>

## enum `ShapeError`

```weir
pub enum ShapeError: copy {
    from Side(Int),
    Empty,
}
```

Why a shape cannot be drawn; `?` on a `Result<_, Int>` wraps the `Int` by `Side`.

Variants:

- <a id="variant.ShapeError.Side"></a>`from Side(Int)`: A side of this length.
- <a id="variant.ShapeError.Empty"></a>`Empty`

<a id="effect.Log"></a>

## effect `Log`

```weir
pub effect Log {
    fn line(n: Int);
    raise fn fail(m: Int) -> !;
}
```

Lines a program writes.

<a id="op.Log.line"></a>

### op `line`

```weir
fn line(n: Int);
```

Control kind `tail`: the clause's result is the op's, and the performer goes on, never aborted or suspended.

Writes line `n`.

<a id="op.Log.fail"></a>

### op `fail`

```weir
raise fn fail(m: Int) -> !;
```

Control kind `raise`: the clause never resumes, and the perform unwinds to the handler's `with`.

Gives up with `m`: the `with` ends there.

<a id="fn.area"></a>

## fn `area`

```weir
pub fn area(s: Shape) -> Int with Panic
```

The area of `s`, rounded down, in the units of its size.

Committed interface (`shapes.iface`):

```text
bound Panic: Panic { panic: terminal } any
scheduling point: Panic not quiet
```

<a id="fn.points"></a>

## fn `points`

```weir
pub fn points(n: Int) -> Buf<Point> with Alloc
```

A [`Buf`](std/std.buf.md#struct.Buf) of `n` points at the origin.

Committed interface (`shapes.iface`):

```text
bound Alloc: Alloc any
may diverge
aborts: Alloc.alloc
```

<a id="handler.Count"></a>

## handler `Count`

```weir
pub handler Count(mut n: Int) for Log -> Int
```

Counts the lines of a [`Log`](#effect.Log); `fail` ends the `with` with its code.

Handles [`Log`](#effect.Log), with clauses:

- <a id="clause.Count.line"></a>`fn line(k: Int)`
- <a id="clause.Count.fail"></a>`fn fail(m: Int)`: Answers `m`.

<a id="trait.Rank"></a>

## trait `Rank`

```weir
pub trait Rank {
    fn rank(&self) -> Int;
}
```

How two values compare.

Implementations:

- `impl Rank for Point`

<a id="method.Rank.rank"></a>

### method `rank`

```weir
fn rank(&self) -> Int;
```

Lower is better.

<a id="fn.perimeter"></a>

## fn `perimeter`

```weir
pub fn perimeter(a: Int) -> Int
```

The perimeter of a square of side `a`; not blessed into `shapes.iface` yet.

Not in the committed interface (`shapes.iface`): `weir interface --bless` publishes it.
