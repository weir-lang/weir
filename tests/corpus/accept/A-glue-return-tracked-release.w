// corpus.md §5.K.60 A-glue-return-tracked-release ✅ R-Owner: a `return` out of drop glue that `destroy` of a tracked arena runs leaves the arena's release, and its backing's `free`, at the `destroy`
// `destroy t` runs `S`'s glue, whose `return` leaves it from inside a field loop; the release goes on, `G`'s field borrow ends, and `t`'s chunks go back through `al.free` (R-Owner clause 10). The check enters `al` at `destroy t`, and the control-conformance oracle reads the backing's clause there, as after the glue's tail: the glue's exit restores the point the `destroy` entered it from (decisions 721, 722, 838). Trace `field`, `gdrop`.
//~ OUTCOME value 0
//~ TRACE field, gdrop
struct G: destruct {
    v: Int,
} drop { event("gdrop") }

struct S: destruct {
    r: &G,
} drop {
    comptime for f in fields<P>() {
        event("field");
        return ()
    };
    event("unreached")
}

struct P: forget copy {
    x: Int,
    y: Int,
}

fn main[al: Alloc]() -> Int {
    let g = G { v: 1 };
    let t = tracked_arena[al]();
    let s = alloc_ref(t, S { r: &g });
    destroy t;
    destroy g;
    0
}
