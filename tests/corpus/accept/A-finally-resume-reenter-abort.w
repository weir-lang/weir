// corpus.md §5.K.15 A-finally-resume-reenter-abort ✅ `finally` resumes the parked body, which re-enters `fallible fail() { abort(2) }`

// That abort stops at the delimiter `resume` reinstalls, so it is not a `finally` edge to its own handler (R-Conform) and does not cross the frame at `resume` (R-Edge). Value 1, trace `resumed, finally`. (kills `src/check/handlers.rs:417:42: replace < with <= in Checker<'p>::check_with`)
//~ OUTCOME value 1
//~ TRACE resumed, finally
effect Job { once op park() -> Unit; fallible op fail() -> Int; }
handler J(mut q: Queue[Unit, once]) for Job {
    once park() cont k { push(self.q, k); 1 }
    fallible fail() { abort(2) }
    finally { let k = pop(self.q); let r = resume k(()); event("finally"); drop_empty(self.q) }
}
fn main() -> Int {
    with j = J(queue()) { j.park(); event("resumed"); let n = j.fail(); event("unreached"); n }
}
