// A raise through two frames with guards: each guard runs once, innermost first, a `raise` whose
// clause raises in turn passes its own `finally`, and a recursion's frames are told apart.
effect Bail { raise op bail(n: Int, m: Str) -> !; }
effect Outer { raise op out(n: Int) -> !; }

handler Catch(k: Int) for Bail {
    raise bail(n: Int, m: Str) { event(m); n +% self.k }
    finally { event("catch ends") }
}

handler Pass[o: Outer](mut seen: Int) for Bail {
    raise bail(n: Int, m: Str) { self.seen = n; o.out(self.seen +% 1) }
    finally { event("pass ends") }
}

handler Top for Outer { raise out(n: Int) { event("top"); n } }

fn low[b: Bail](n: Int) -> Int {
    if 3 < n { b.bail(n, "low") } else { n }
}

fn mid[b: Bail](n: Int) -> Int {
    let a = low[b](n) on_abort { event("mid inner") } on_abort { event("mid outer") };
    a +% 1
}

fn high[b: Bail](n: Int) -> Int {
    { mid[b](n) } on_abort { event("high") }
}

// The second `with` of one handler: the unwind passes the inner frame when the outer is meant.
fn nest[b: Bail](n: Int) -> Int {
    with c = Catch(100) {
        if n == 0 { high[b](50) } else { nest[c](n -% 1) }
    }
}

fn main() -> Int {
    let small = with b = Catch(1) { high[b](2) };
    let caught = with b = Catch(1) { high[b](7) };
    let outer = with b = Catch(1000) { nest[b](2) };
    let passed = with o = Top { (with b = Pass[o](0) { high[b](9) }) +% 1000 };
    small +% caught *% 10 +% outer *% 100 +% passed *% 100000
}
