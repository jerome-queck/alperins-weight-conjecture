module

public import AWC.MarkedMap

/-! # A uniform lower bound for a residue of a Galois function field -/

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

open IntermediateField in
def LabelBound (κ : Type*) [Field κ] [Algebra κ E] {J : Type*} (x : E) (c : J → S)
    (p h d : ℕ) : Prop :=
  ∃ F : IntermediateField κ E,
    (∀ y : F, IsSeparable (markedField κ x c) y.val) ∧
    ∀ j : ℕ, p^j ∣ finrank F E * d → j ≤ h

namespace Specialization
variable (H : Specialization P r C D d)

open IntermediateField
variable {κ J : Type*} [Field κ] [Algebra κ E] [Fintype J]
    {p h : ℕ} [Fact p.Prime] [CharP S p] [ExpChar κ p] [PerfectRing κ p]
    {x : Eˣ} [Algebra.IsSeparable S⟮(x:E)⟯ E] {c : J → S}
include H

theorem lower (hw : Function.Injective w)
    (he : IsIntegrallyClosedIn S E) (hg : 1 ≤ genus S E)
    (hx : Transcendental S (x:E))
    (hs : ∀ b, powerDegree S p b = (p^b)^Fintype.card J)
    (hd : LabelBound κ (x:E) c p h (finrank B Y))
    (hn : h < Fintype.card J)
    (T : J → Place S E) (hi : Function.Injective T)
    (ho : ∀ i, 0 < (T i).ord (localCoord (x:E) c i))
    (hp : ∀ i, (T i).degree = 1) :
    (Fintype.card J : ℤ) * finrank E L ≤ markedNu S (fibre C L (labels T)) +
      (2 * finrank S⟮(x:E)⟯ E + h)*finrank E L := by
  let M := fixedPart E L
  obtain ⟨F,hf₀,hd⟩ := hd
  let _ := charP_of_injective_algebraMap (algebraMap S E).injective p
  let _ := charP_of_injective_algebraMap (algebraMap E M).injective p
  let _ := H.compat.fixed_pure (p := p) H.onto hw
  let _ := fixed_galois (E := E) (L := L)
  let _ := ((algebraMap E L).comp (algebraMap κ E)).toAlgebra
  let _ : IsScalarTower κ E L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let R := algebraicClosure S M
  have hM : IsFunctionField S M := H.hE.finite_extension
  let _ := hM.finiteDimensional_algebraicClosure
  let _ : IsScalarTower S M L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower S R L := IsScalarTower.to₁₂₄ S R M L
  obtain ⟨a,ht,ht',hf⟩ := constant_tower (S := S) (C := R) H.hL H.hl
  have hf' (j : ℕ) (hj : p^j ∣ finrank F M) : j ≤ h := by
    apply hd
    rw [H.degree_eq hw,← finrank_mul_finrank E M L,
      show finrank F E * (Fintype.card I * (finrank E M * finrank M L)) =
        finrank F E * finrank E M * (Fintype.card I * finrank M L) from by ring,
      finrank_mul_finrank]
    exact dvd_mul_of_dvd_left hj _
  exact mixed_hurwitz (L := M) (C := R) (K := κ) (F := F) H.hL H.hl H.hE
    hM.algebraicClosure he inferInstance hg hx (map_separating _) hs
    (fun y => by
      rw [← marked_map,IsScalarTower.algebraMap_apply _ E]
      exact map_separable _ _ (hf₀ y)) hf' hn T hi ho hp

end Specialization
end AWC.Curve
