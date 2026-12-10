// corpus.md §5.K.33 A-rc-release-glue-ran-handle ✅ a tracked release runs a cell's glue before the last handle to it, held by an earlier tracked object, is dropped: that drop only decrements
// (kills `src/interp/drop.rs:512:32: replace match guard self.objs[o].destroyed() with true in M<'a, 'p, 't>::destroy_rc`, `src/interp/drop.rs:517:79: replace > with == in M<'a, 'p, 't>::destroy_rc`, `src/interp/drop.rs:517:79: replace > with < in M<'a, 'p, 't>::destroy_rc`, `src/interp/region.rs:89:9: replace Region::releasing -> bool with false`, `src/interp/region.rs:89:20: replace == with != in Region::releasing`, `src/interp/region.rs:94:9: replace Region::start_release with ()`, `src/interp/region.rs:94:23: replace == with != in Region::start_release`) `w`, made before the cell `b`, holds `b`'s only handle after the swap, made in `with_lock` on the `Mutex` the arena object holds it in (decision 7750: a `replace` of the `Rc` field in place through the `Ref` is W-Type clause 21). The release goes in reverse: `b`'s cell runs its glue first (count 1), then `W`'s glue drops the handle, which during the release only decrements (native `rc_dec`); skipping the cell's glue moves it after `w`, and a release not marked releasing finds the cell destroyed (object-liveness). Value `()`, trace `swapped, b, b, w`.
//~ OUTCOME value ()
//~ TRACE swapped, b, b, w
struct B: destruct { x: Int } drop { event("b") }
struct W: destruct { b: Mutex[Rc[home] B] } drop { event("w") }
fn main[al: Alloc, l: Lock]() -> Unit {
    let t = tracked_arena[al]();
    let a = with t { rc[t.alloc](B { x: 0 }) };
    let w = alloc_ref(t, W { b: mutex(a) });
    let old = with t { l.with_lock(&w.b, |p: &mut Rc[t] B| -> Rc[t] B { replace(p, rc[t.alloc](B { x: 1 })) }) };
    event("swapped");
    destroy[] old;
    destroy t
}
