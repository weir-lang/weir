# Module `geo::units::len`

Lengths in whole units, for [`shapes`](geo.shapes.md).

Source: `units/len.weir`; committed interface: `units/len.iface`. [Index](index.md)

- fn [`meters`](#fn.meters): Metres in `k` kilometres, trapping past `Int`'s range.

<a id="fn.meters"></a>

## fn `meters`

```weir
pub fn meters(k: Int) -> Int with Panic
```

Metres in `k` kilometres, trapping past `Int`'s range.

Committed interface (`units/len.iface`):

```text
bound Panic: Panic { panic: terminal } any
scheduling point: Panic not quiet
```
