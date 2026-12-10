// corpus.md §5.K.56 R-framealloc-destroy-glue-cycle ❌ R-FrameAlloc: a suspending function destroys a struct whose drop glue calls it again (decision 680)
// `go` destroys an `S`, so its frame-graph edges reach the glue of the structs it names (R-NoAmbient clause 2), `S`'s among them, and that glue calls `go`: the glue's suspending call is on a frame cycle, and `go` takes no `Alloc` for its frame (R-FrameAlloc clause 5). Static only: the unchecked run ends with value `()`. (kills `replace || with && in call_graph` at the frame graph's `frame_by_type[m].glue || …`)
//~ ERROR R-FrameAlloc @6
effect P { linear op park() -> Unit; }
handler H for P { linear park() cont k { resume k(()) } }
struct S: destruct {} drop[c: P] { go[c](false) }
fn go[c: P](again: Bool) -> Unit {
    c.park();
    if again { let s = S {}; destroy[c] s } else { () }
}
fn main() -> Unit { with c = H { go[c](true) } }
