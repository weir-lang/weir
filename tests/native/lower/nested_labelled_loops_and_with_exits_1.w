// Replaces tests/native.rs `nested_labelled_loops_and_with_exits_differential`.
effect Log { tail op mark(s: Str) -> Unit; }
handler HOuter(tag: Str) for Log {
    tail mark(s: Str) { event(s) }
    finally { event(self.tag) }
}
handler HInner(tag: Str) for Log {
    tail mark(s: Str) { event(s) }
    finally { event(self.tag) }
}

fn run_nested() -> Int {
    let i = 0;
    let total = 0;
    let outer_val = loop 'outer {
        i = i +% 1;
        with o = HOuter("fin_outer") {
            o.mark("enter_outer_with");
            let j = 0;
            let inner_val = loop 'inner {
                j = j +% 1;
                with w = HInner("fin_inner") {
                    w.mark("enter_inner_with");
                    if i == 1 {
                        if j < 2 {
                            total = total +% 1;
                            continue 'inner
                        } else {
                            break 'inner total +% 10
                        }
                    } else if i == 2 {
                        total = total +% 100;
                        continue 'outer
                    } else {
                        if coin() {
                            break 'outer total +% 1000
                        } else {
                            return total +% 5000
                        }
                    }
                }
            };
            total = total +% inner_val;
            if coin() {
                continue 'outer
            } else {
                break 'outer total +% 200
            }
        }
    };
    outer_val +% 7
}

fn main() -> Int {
    let r = run_nested();
    if coin() {
        return r
    } else {
        r +% 1
    }
}

//> outcome: value 220
//> trace: enter_outer_with, enter_inner_with, fin_inner, enter_inner_with, fin_inner, fin_outer
