module

public import AWC.NoGaloisResidue
public import AWC.Inertia
public import AWC.Reduction

/-! # Equality of degrees and faithfulness on a single residue field -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry WeilDivisor
open AWC.Valued
variable {K B Y S E C L Γ I : Type*}
    [Field K] [Field B] [Field Y] [Algebra K B] [Algebra K Y] [Algebra B Y]
    [IsScalarTower K B Y] [FiniteDimensional B Y]
    [Field S] [Field E] [Field C] [Field L]
    [Algebra S E] [Algebra S C] [Algebra C L] [Algebra S L] [Algebra E L]
    [IsScalarTower S C L] [IsScalarTower S E L]
    [FiniteDimensional E L] [FiniteDimensional S C]
    [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {u : Valuation B Γ} {w : I → Valuation Y Γ}

open Filter
variable [IsGalois B Y] [Fintype I] [Nonempty I]
    {P : Places v w S (fun _ => L)} {r : Reduction u E}
    {D : Divisor K B} {d : Divisor S E}
    {A : Finset (Place K B)} {a : Finset (Place S E)}

section
omit [FiniteDimensional B Y] [Algebra S E] [IsScalarTower S E L] [FiniteDimensional E L]
  [IsGalois B Y] [Fintype I]

def Compatible.on_base (h : Compatible P r) : Places u w E (fun _ => L) :=
  ⟨h.over,r,P.res,fun a ha i => h.restrict i a ha⟩

omit [Algebra K B] [IsScalarTower K B Y] [Nonempty I] in
theorem Compatible.prolong (h : Compatible P r) (i : I) : Prolongation r (P.res i) :=
  ⟨h.over i,h.restrict i⟩

theorem Compatible.onto (h : Compatible P r) (ho : Function.Surjective v) :
    Function.Surjective u := by
  let i := Classical.arbitrary I
  intro t
  obtain ⟨c,rfl⟩ := ho t
  exact ⟨algebraMap K B c,by rw [← h.over i,← IsScalarTower.algebraMap_apply,P.over i]⟩

omit [Algebra K B] [IsScalarTower K B Y] [Nonempty I] in
theorem Compatible.preserves [Subsingleton I] (h : Compatible P r) (i : I)
    (g : Gal(Y/B)) : Preserves (w i) g := by
  obtain ⟨j,hj⟩ := h.orbit i g
  rwa [Subsingleton.elim j i] at hj

end

namespace Specialization
variable (H : Specialization P r C D d)
include H

theorem degree_eq (hd : Function.Injective w) :
    finrank B Y = Fintype.card I * finrank E L :=
  le_antisymm H.degree_le (H.compat.on_base.sum_le (H.compat.onto H.onto) hd)

theorem galois [Subsingleton I] (hd : Function.Injective w)
    {p : ℕ} [Fact p.Prime] [CharP L p] (hc : CoreFree p Gal(Y/B)) :
    IsGalois E L := by
  let i := Classical.arbitrary I
  let f := (H.compat.prolong i).action (H.compat.preserves i)
  have hi : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp
    (hc _ inferInstance ((H.compat.prolong i).p_kernel _ (H.compat.onto H.onto)))
  have ht := Nat.card_le_card_of_injective f hi
  rw [IsGalois.card_aut_eq_finrank B Y,H.degree_eq hd,
    Fintype.card_eq_one_iff.mpr ⟨i,fun _ => Subsingleton.elim _ _⟩,one_mul] at ht
  apply IsGalois.of_card_aut_eq_finrank
  exact le_antisymm (by rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le) ht

end Specialization
end AWC.Curve
