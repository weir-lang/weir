// A `par` branch whose `with` runs a clause re-entered under its own `cancel` (R-FrameAlloc clause
// 8): the branch's function counts as one that may suspend, its unfinished clause instance being a
// callee, so the frame pass lays out a frame for the wrapper to step (it sized one it never laid
// out: an internal error, decision 3581).
// Replaces tests/native.rs `par_branch_self_cancelling_clause_differential`.
handler Can[al: Alloc] for Io { once readable() cont k { if coin() { cancel k; 0 } else { resume k(()) } } }
effect T { tail op t() -> Unit; }
handler Fan[th: Threads, al: Alloc] for T shared strict cross {
    tail t() {
        par[th] i in 0..2 {
            with c = Can[al] { c.readable(); 1 };
            ()
        }
    }
}
fn main[th: Threads, al: Alloc]() -> Int { with f = Fan[th, al] { f.t() }; 1 }

//> outcome: value 1
//> trace:
