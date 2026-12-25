/-
Lawful `==` on what `stable` and `finish` compare.
-/
module

public import KW.Refine.EffWhy
public import KW.Refine.Monad

@[expose] public section

namespace KW.Refine
open KW.Check

deriving instance ReflBEq, LawfulBEq for Destr
deriving instance ReflBEq, LawfulBEq for CapSig
deriving instance ReflBEq, LawfulBEq for TParam
deriving instance ReflBEq, LawfulBEq for Inst
deriving instance ReflBEq, LawfulBEq for Bound
deriving instance ReflBEq, LawfulBEq for AnswerKind
deriving instance ReflBEq, LawfulBEq for CTy
deriving instance ReflBEq, LawfulBEq for Answer
deriving instance ReflBEq, LawfulBEq for ResumeEnv
deriving instance ReflBEq, LawfulBEq for Eff
deriving instance ReflBEq, LawfulBEq for OpRes
deriving instance ReflBEq, LawfulBEq for WithFacts
deriving instance ReflBEq, LawfulBEq for HandlerIface
deriving instance ReflBEq, LawfulBEq for Footprint
deriving instance ReflBEq, LawfulBEq for Summary

end KW.Refine
