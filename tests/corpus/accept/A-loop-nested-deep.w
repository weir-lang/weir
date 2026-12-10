// corpus.md §5.L.3 A-loop-nested-deep ✅ Nested loops reach their fixpoints in passes polynomial in their depth
// 24 nested loops, each counting once to 1. Each loop's head is iterated to its fixpoint in every pass of the loops around it, from the fixpoint its run in the previous pass reached when it is entered in a state at or above that run's (decision 564): the check takes passes quadratic in the depth, not 2^24. The result is `i0 + i23`, 2.
//~ OUTCOME value 2
fn main() -> u32 {
  let s = 0u32;
  let i0 = 0u32;
  loop {
    if i0 < 1u32 {
      i0 = add_proved(i0, 1u32);
      let i1 = 0u32;
      loop {
        if i1 < 1u32 {
          i1 = add_proved(i1, 1u32);
          let i2 = 0u32;
          loop {
            if i2 < 1u32 {
              i2 = add_proved(i2, 1u32);
              let i3 = 0u32;
              loop {
                if i3 < 1u32 {
                  i3 = add_proved(i3, 1u32);
                  let i4 = 0u32;
                  loop {
                    if i4 < 1u32 {
                      i4 = add_proved(i4, 1u32);
                      let i5 = 0u32;
                      loop {
                        if i5 < 1u32 {
                          i5 = add_proved(i5, 1u32);
                          let i6 = 0u32;
                          loop {
                            if i6 < 1u32 {
                              i6 = add_proved(i6, 1u32);
                              let i7 = 0u32;
                              loop {
                                if i7 < 1u32 {
                                  i7 = add_proved(i7, 1u32);
                                  let i8 = 0u32;
                                  loop {
                                    if i8 < 1u32 {
                                      i8 = add_proved(i8, 1u32);
                                      let i9 = 0u32;
                                      loop {
                                        if i9 < 1u32 {
                                          i9 = add_proved(i9, 1u32);
                                          let i10 = 0u32;
                                          loop {
                                            if i10 < 1u32 {
                                              i10 = add_proved(i10, 1u32);
                                              let i11 = 0u32;
                                              loop {
                                                if i11 < 1u32 {
                                                  i11 = add_proved(i11, 1u32);
                                                  let i12 = 0u32;
                                                  loop {
                                                    if i12 < 1u32 {
                                                      i12 = add_proved(i12, 1u32);
                                                      let i13 = 0u32;
                                                      loop {
                                                        if i13 < 1u32 {
                                                          i13 = add_proved(i13, 1u32);
                                                          let i14 = 0u32;
                                                          loop {
                                                            if i14 < 1u32 {
                                                              i14 = add_proved(i14, 1u32);
                                                              let i15 = 0u32;
                                                              loop {
                                                                if i15 < 1u32 {
                                                                  i15 = add_proved(i15, 1u32);
                                                                  let i16 = 0u32;
                                                                  loop {
                                                                    if i16 < 1u32 {
                                                                      i16 = add_proved(i16, 1u32);
                                                                      let i17 = 0u32;
                                                                      loop {
                                                                        if i17 < 1u32 {
                                                                          i17 = add_proved(i17, 1u32);
                                                                          let i18 = 0u32;
                                                                          loop {
                                                                            if i18 < 1u32 {
                                                                              i18 = add_proved(i18, 1u32);
                                                                              let i19 = 0u32;
                                                                              loop {
                                                                                if i19 < 1u32 {
                                                                                  i19 = add_proved(i19, 1u32);
                                                                                  let i20 = 0u32;
                                                                                  loop {
                                                                                    if i20 < 1u32 {
                                                                                      i20 = add_proved(i20, 1u32);
                                                                                      let i21 = 0u32;
                                                                                      loop {
                                                                                        if i21 < 1u32 {
                                                                                          i21 = add_proved(i21, 1u32);
                                                                                          let i22 = 0u32;
                                                                                          loop {
                                                                                            if i22 < 1u32 {
                                                                                              i22 = add_proved(i22, 1u32);
                                                                                              let i23 = 0u32;
                                                                                              loop {
                                                                                                if i23 < 1u32 {
                                                                                                  i23 = add_proved(i23, 1u32);
                                                                                                  s = i0 +% i23;
                                                                                                  ()
                                                                                                } else { break }
                                                                                              };
                                                                                              ()
                                                                                            } else { break }
                                                                                          };
                                                                                          ()
                                                                                        } else { break }
                                                                                      };
                                                                                      ()
                                                                                    } else { break }
                                                                                  };
                                                                                  ()
                                                                                } else { break }
                                                                              };
                                                                              ()
                                                                            } else { break }
                                                                          };
                                                                          ()
                                                                        } else { break }
                                                                      };
                                                                      ()
                                                                    } else { break }
                                                                  };
                                                                  ()
                                                                } else { break }
                                                              };
                                                              ()
                                                            } else { break }
                                                          };
                                                          ()
                                                        } else { break }
                                                      };
                                                      ()
                                                    } else { break }
                                                  };
                                                  ()
                                                } else { break }
                                              };
                                              ()
                                            } else { break }
                                          };
                                          ()
                                        } else { break }
                                      };
                                      ()
                                    } else { break }
                                  };
                                  ()
                                } else { break }
                              };
                              ()
                            } else { break }
                          };
                          ()
                        } else { break }
                      };
                      ()
                    } else { break }
                  };
                  ()
                } else { break }
              };
              ()
            } else { break }
          };
          ()
        } else { break }
      };
      ()
    } else { break }
  };
  s
}
//| let i0 = 0; while i0 < 1 { i0 = i0 +% 1; let i1 = 0; while i1 < 1 { … 24 levels … s = i0 +% i23; … } }
//| s   // value 2
