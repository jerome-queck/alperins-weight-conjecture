module

public import AWC.PrescribeResidue

/-! # The residue field of a valued ultrapower -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Filter IntermediateField
variable {K L Γ : Type*} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ]

namespace Hyper
variable {S : Type*} [Field S] {v : Valuation K Γ}

def residue (r : Reduction v S) : Reduction (val v) (Hyper S) where
  red := Germ.map r.red
  add {x y} := by
    induction x using Germ.inductionOn with
    | h a =>
      induction y using Germ.inductionOn with
      | h b =>
        intro ha hb
        exact Germ.coe_eq.mpr (((Germ.coe_le.mp ha).and (Germ.coe_le.mp hb)).mono
          fun _ h => r.add h.1 h.2)
  mul {x y} := by
    induction x using Germ.inductionOn with
    | h a =>
      induction y using Germ.inductionOn with
      | h b =>
        intro ha hb
        exact Germ.coe_eq.mpr (((Germ.coe_le.mp ha).and (Germ.coe_le.mp hb)).mono
          fun _ h => r.mul h.1 h.2)
  zero {x} := by
    induction x using Germ.inductionOn with
    | h a =>
      intro ha
      have he := Germ.coe_le.mp ha
      exact ⟨fun h => Germ.coe_lt.mpr ((he.and (Germ.coe_eq.mp h)).mono
        fun _ e => (r.zero e.1).mp e.2),
        fun h => Germ.coe_eq.mpr ((Germ.coe_lt.mp h).mono fun _ e => (r.zero e.le).mpr e)⟩
  one := congrArg (Germ.const (l := U)) r.one
  onto y := by
    obtain ⟨b,rfl⟩ := repr y
    choose a ha he using fun i => r.onto (b i)
    exact ⟨a,Germ.coe_le.mpr (Eventually.of_forall ha),Germ.coe_eq.mpr (Eventually.of_forall he)⟩

theorem residue_const (r : Reduction v S) (c : K) :
    (residue r).red (embed K c) = embed S (r.red c) := rfl

end Hyper
end AWC.Valued
