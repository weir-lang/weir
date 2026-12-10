// corpus.md §5.K.14 R-queue-empty-discard-destroy ❌ R-Linear

// An empty queue holds no continuation: `discard` and `destroy` of one are R-Linear but trip no resume monitor; unchecked, the run reaches the unconsumed `l` (linear monitor). (kills `src/interp.rs:1598:32: replace match guard !self.queues[q].is_empty() with true in M<'a, 'p>::leak`, `src/interp.rs:1944:32: replace match guard !self.queues[q].is_empty() with true in M<'a, 'p>::destroy`)
//~ ERROR R-Linear @11
//~ ERROR R-Linear @13
//~ ERROR R-Linear @14
//~ UNCHECKED violation linear
struct L: linear { v: Int }
fn main() -> Unit {
    let q1: Queue[Unit, once] = queue();
    discard q1;
    let q2: Queue[Unit, once] = queue();
    destroy q2;
    let l = L { v: 1 };
    ()
}
//| let q1: Queue[Unit, once] = queue();
//| discard q1;
//| let q2: Queue[Unit, once] = queue();
//| destroy q2;
//| let l = L { v: 1 };
