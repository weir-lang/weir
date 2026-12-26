// Decisions 556 and 14690: an outcome report lost to a closed pipe ends the process by SIGPIPE,
// never as a success, though the runtime ignores SIGPIPE for its devices' pipes and sockets; a run
// printing nothing ends normally (`std::process::Command` starts the child with the default
// disposition).
// Replaces tests/native.rs `closed_stdout_ends_by_sigpipe_only_when_output_is_lost`.
fn main() -> Int { 7 }

//> outcome: value 7
//> trace:
