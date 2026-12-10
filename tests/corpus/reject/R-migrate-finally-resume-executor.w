// corpus.md §5.K.24 R-migrate-finally-resume-executor ❌ R-Migrate, W-Move: decision 292's shape in the executor form: `J`'s `finally` suspends on `main`'s `WorkStealing` before it resumes the body's parked continuation, so `j`'s exclusive token moves with it (decision 13651's review, probe w292b.w)

//~ ERROR R-Migrate @25
//~ ERROR W-Move @17
//~ ERROR W-Move @18
//~ UNCHECKED violation migration
effect Job {
    once op park() -> Unit;
    fallible op fail() -> Int;
}
handler J[io: Io](mut q: Queue[Unit, once]) for Job {
    once park() cont k { push(self.q, k); 1 }
    fallible fail() { abort(2) }
    finally {
        let k = pop(self.q);
        drop_empty(self.q);
        io.readable() on_abort { cancel k };
        let r = resume k(());
        ()
    }
}
fn main() -> Int {
    with ws = WorkStealing {
        with j = J[ws](queue()) {
            j.park();
            let n = j.fail();
            n
        }
    }
}
