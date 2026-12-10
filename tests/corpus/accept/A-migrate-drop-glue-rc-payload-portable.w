// corpus.md §5.O.5 A-migrate-drop-glue-rc-payload-portable ✅ As A-migrate-drop-glue-portable through the last handle of an `Rc[heap] D`: the release lets go of the handle before `D`'s glue migrates
// Decision 3728.
//~ OUTCOME value 1
struct D: destruct {} drop { with io = WorkStealing { io.readable() } }
fn main[al: Alloc, fr: Free]() -> Int {
    let r = rc[al](D {});
    destroy r;
    1
}
