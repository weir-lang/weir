// corpus.md §5.M.5 A-stderr-root ✅ The root supplies `Stderr`; its `write` is a trace event, a written line's final `\n` left to the trace's separator (value (), trace `stderr:hello, stderr:a line`; decision 4212)


//~ OUTCOME value ()
//~ TRACE stderr:hello, stderr:a line
fn main[e: Stderr]() -> Unit {
    e.write("hello");
    e.write("a line\n")
}
