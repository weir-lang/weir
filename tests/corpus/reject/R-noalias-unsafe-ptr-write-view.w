// corpus.md §5.S.6 R-noalias-unsafe-ptr-write-view ❌ W-Type: an unrelated `let`; unchecked, a pointer `slice_ptr` took from an array's view before a marked `&mut` was made from it writes the element during the call (Miri's `illegal_write6`; decision 9135)
// Without the `let`, the checker accepts it: `a` is made by `ptr_mut(p)` inside `unsafe`, whose `&mut`s must be unique (design decision 65, core.md §8.20, §8.24). `p` carries the view's `noalias` tag (`Value::Ptr::via`), `a`'s parent; `f` writes `*a`, then `ptr_write(y, 2)` writes the element through `y`, a copy of `p`, which is not based on `a`: another route, `noalias`, which the monitor names the `unsafe` code's obligation, both routes having gone through the user's own raw-pointer built-ins (decision 10820). Rust's `illegal_write6` is undefined behaviour under Stacked and Tree Borrows. Decision 9131 made every write `raw_put` makes keep the tag of the reference walked last (`&*a`), so the write counted as through `a` and the run ended `value 2`; a raw access now goes through its pointer's tag.
//~ ERROR W-Type @7
//~ UNCHECKED violation noalias
fn f(a: &mut Int, y: Ptr[_] Int) -> Int { *a = 1; let b = &*a; unsafe { ptr_write(y, 2) }; *a }
fn main() -> Int {
    let bad: Bool = 1;
    let x = [0];
    let p = slice_ptr(array_view_mut(&mut x));
    f(unsafe { ptr_mut(p) }, p)
}
