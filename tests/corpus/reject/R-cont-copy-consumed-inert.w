// corpus.md §5.K.14 R-cont-copy-consumed-inert ❌ R-Kinds, R-Linear, W-ExplicitDrop, W-Move

// Copies of a `copy` struct share its continuation; once one copy's is resumed, dropping, discarding or destroying another's is not a resume violation; unchecked, the run reaches the undestroyed copy `f` (explicit-drop monitor). (kills `src/interp.rs:1557:31: replace match guard self.conts[c].state == ContState::Fresh with true in M<'a, 'p>::dropped`, `src/interp.rs:1594:31: replace match guard self.conts[c].state == ContState::Fresh with true in M<'a, 'p>::leak`, `src/interp.rs:1948:31: replace match guard self.conts[c].state == ContState::Fresh with true in M<'a, 'p>::destroy`)
//~ ERROR R-Kinds @11
//~ ERROR W-ExplicitDrop @15
//~ ERROR R-Linear @16
//~ ERROR W-Move @16
//~ ERROR R-Linear @18
//~ ERROR R-Linear @19
//~ UNCHECKED violation explicit-drop
struct C: forget copy { k: Cont[Unit, once] }
effect Park { once op park() -> Unit; }
handler Copies[al: Alloc] for Park {
    once park() cont k {
        let c = C { k: k }; let d = c; let e = c; let f = c;
        let k1 = c.k; let k2 = d.k; let k3 = e.k; let k4 = f.k;
        resume k1(());
        discard k2;
        destroy k3;
        ()
    }
}
fn main[al: Alloc]() -> Unit { with p = Copies[al] { p.park() } }
//| struct C: forget copy { k: Cont[Unit, once] }
//| once park() cont k {
//|     let c = C { k: k }; let d = c; let e = c; let f = c;
//|     let k1 = c.k; let k2 = d.k; let k3 = e.k; let k4 = f.k;
//|     resume k1(()); discard k2; destroy k3; ()
//| }
