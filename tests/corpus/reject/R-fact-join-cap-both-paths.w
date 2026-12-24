// corpus.md §5.W.1 R-fact-join-cap-both-paths ❌ R-EntryFact (R-OverflowFact clause 6): a join that would give `h` 65 bounds whose constant the first path has and 5 the second has keeps none of them
// The cap counts a term's bounds at a join together, whichever path a bound comes from, so more facts in one branch never let the 5 through that fewer would lose.
//~ ERROR R-EntryFact @151
fn near(a: Int, b: Int) -> Int requires a <= b + 10 { a }
fn f(c: Bool, h: Int, s0: Int, s1: Int, s2: Int, s3: Int, s4: Int, s5: Int, s6: Int, s7: Int, s8: Int, s9: Int, s10: Int, s11: Int, s12: Int, s13: Int, s14: Int, s15: Int, s16: Int, s17: Int, s18: Int, s19: Int, s20: Int, s21: Int, s22: Int, s23: Int, s24: Int, s25: Int, s26: Int, s27: Int, s28: Int, s29: Int, s30: Int, s31: Int, s32: Int, s33: Int, s34: Int, s35: Int, s36: Int, s37: Int, s38: Int, s39: Int, s40: Int, s41: Int, s42: Int, s43: Int, s44: Int, s45: Int, s46: Int, s47: Int, s48: Int, s49: Int, s50: Int, s51: Int, s52: Int, s53: Int, s54: Int, s55: Int, s56: Int, s57: Int, s58: Int, s59: Int, s60: Int, s61: Int, s62: Int, s63: Int, s64: Int, r0: Int, r1: Int, r2: Int, r3: Int, r4: Int) -> Int {
    if c {
        if h > 10 { return 0 }
        else if s0 < 0 { return 0 }
        else if s1 < 0 { return 0 }
        else if s2 < 0 { return 0 }
        else if s3 < 0 { return 0 }
        else if s4 < 0 { return 0 }
        else if s5 < 0 { return 0 }
        else if s6 < 0 { return 0 }
        else if s7 < 0 { return 0 }
        else if s8 < 0 { return 0 }
        else if s9 < 0 { return 0 }
        else if s10 < 0 { return 0 }
        else if s11 < 0 { return 0 }
        else if s12 < 0 { return 0 }
        else if s13 < 0 { return 0 }
        else if s14 < 0 { return 0 }
        else if s15 < 0 { return 0 }
        else if s16 < 0 { return 0 }
        else if s17 < 0 { return 0 }
        else if s18 < 0 { return 0 }
        else if s19 < 0 { return 0 }
        else if s20 < 0 { return 0 }
        else if s21 < 0 { return 0 }
        else if s22 < 0 { return 0 }
        else if s23 < 0 { return 0 }
        else if s24 < 0 { return 0 }
        else if s25 < 0 { return 0 }
        else if s26 < 0 { return 0 }
        else if s27 < 0 { return 0 }
        else if s28 < 0 { return 0 }
        else if s29 < 0 { return 0 }
        else if s30 < 0 { return 0 }
        else if s31 < 0 { return 0 }
        else if s32 < 0 { return 0 }
        else if s33 < 0 { return 0 }
        else if s34 < 0 { return 0 }
        else if s35 < 0 { return 0 }
        else if s36 < 0 { return 0 }
        else if s37 < 0 { return 0 }
        else if s38 < 0 { return 0 }
        else if s39 < 0 { return 0 }
        else if s40 < 0 { return 0 }
        else if s41 < 0 { return 0 }
        else if s42 < 0 { return 0 }
        else if s43 < 0 { return 0 }
        else if s44 < 0 { return 0 }
        else if s45 < 0 { return 0 }
        else if s46 < 0 { return 0 }
        else if s47 < 0 { return 0 }
        else if s48 < 0 { return 0 }
        else if s49 < 0 { return 0 }
        else if s50 < 0 { return 0 }
        else if s51 < 0 { return 0 }
        else if s52 < 0 { return 0 }
        else if s53 < 0 { return 0 }
        else if s54 < 0 { return 0 }
        else if s55 < 0 { return 0 }
        else if s56 < 0 { return 0 }
        else if s57 < 0 { return 0 }
        else if s58 < 0 { return 0 }
        else if s59 < 0 { return 0 }
        else if s60 < 0 { return 0 }
        else if s61 < 0 { return 0 }
        else if s62 < 0 { return 0 }
        else if s63 < 0 { return 0 }
        else if s64 < 0 { return 0 }
        else if r0 < 1 { return 0 }
        else if r1 < 1 { return 0 }
        else if r2 < 1 { return 0 }
        else if r3 < 1 { return 0 }
        else if r4 < 1 { return 0 } else { () }
    } else {
        if h > 20 { return 0 }
        else if s0 < 11 { return 0 }
        else if s1 < 11 { return 0 }
        else if s2 < 11 { return 0 }
        else if s3 < 11 { return 0 }
        else if s4 < 11 { return 0 }
        else if s5 < 11 { return 0 }
        else if s6 < 11 { return 0 }
        else if s7 < 11 { return 0 }
        else if s8 < 11 { return 0 }
        else if s9 < 11 { return 0 }
        else if s10 < 11 { return 0 }
        else if s11 < 11 { return 0 }
        else if s12 < 11 { return 0 }
        else if s13 < 11 { return 0 }
        else if s14 < 11 { return 0 }
        else if s15 < 11 { return 0 }
        else if s16 < 11 { return 0 }
        else if s17 < 11 { return 0 }
        else if s18 < 11 { return 0 }
        else if s19 < 11 { return 0 }
        else if s20 < 11 { return 0 }
        else if s21 < 11 { return 0 }
        else if s22 < 11 { return 0 }
        else if s23 < 11 { return 0 }
        else if s24 < 11 { return 0 }
        else if s25 < 11 { return 0 }
        else if s26 < 11 { return 0 }
        else if s27 < 11 { return 0 }
        else if s28 < 11 { return 0 }
        else if s29 < 11 { return 0 }
        else if s30 < 11 { return 0 }
        else if s31 < 11 { return 0 }
        else if s32 < 11 { return 0 }
        else if s33 < 11 { return 0 }
        else if s34 < 11 { return 0 }
        else if s35 < 11 { return 0 }
        else if s36 < 11 { return 0 }
        else if s37 < 11 { return 0 }
        else if s38 < 11 { return 0 }
        else if s39 < 11 { return 0 }
        else if s40 < 11 { return 0 }
        else if s41 < 11 { return 0 }
        else if s42 < 11 { return 0 }
        else if s43 < 11 { return 0 }
        else if s44 < 11 { return 0 }
        else if s45 < 11 { return 0 }
        else if s46 < 11 { return 0 }
        else if s47 < 11 { return 0 }
        else if s48 < 11 { return 0 }
        else if s49 < 11 { return 0 }
        else if s50 < 11 { return 0 }
        else if s51 < 11 { return 0 }
        else if s52 < 11 { return 0 }
        else if s53 < 11 { return 0 }
        else if s54 < 11 { return 0 }
        else if s55 < 11 { return 0 }
        else if s56 < 11 { return 0 }
        else if s57 < 11 { return 0 }
        else if s58 < 11 { return 0 }
        else if s59 < 11 { return 0 }
        else if s60 < 11 { return 0 }
        else if s61 < 11 { return 0 }
        else if s62 < 11 { return 0 }
        else if s63 < 11 { return 0 }
        else if s64 < 11 { return 0 }
        else if r0 < 10 { return 0 }
        else if r1 < 10 { return 0 }
        else if r2 < 10 { return 0 }
        else if r3 < 10 { return 0 }
        else if r4 < 10 { return 0 } else { () }
    };
    near(h, r0)
}
fn main() -> Int { f(true, 1, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9) }
