// Decision 4136: a run ends `exit <code>` and the process exits with that status when `main`
// returns the prelude's `ExitCode`, or when the root's `Exit.exit` unwinds all of `main`, running
// its guards on the way; beside a root `Throw`, each outcome keeps its own line and status.
// Replaces tests/native.rs `exit_status_of_exit_code_and_exit`.
fn inner[x: Exit]() -> Int { x.exit(4u8) }
            fn main[x: Exit]() -> Int {
                event("start");
                let v = inner[x]() on_abort { event("guard") };
                v
            }

//> outcome: exit 4
//> trace: start, guard
