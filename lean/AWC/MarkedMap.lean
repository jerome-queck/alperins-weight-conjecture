-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.ConstantTower
public import TauCeti.FieldTheory.RatFunc.Transcendental

/-! # Transport of the coordinate and label subfields -/

@[expose] public section
noncomputable section
namespace AWC.Curve

section
section
open Module IntermediateField
variable {K E S L I : Type*} [Field K] [Field E] [Field L] [Field S]
  [Algebra E L] [Algebra S L] [Algebra S E] [IsScalarTower S E L]

theorem map_separable (T : IntermediateField S E) (y : E) (hy : IsSeparable T y) :
    IsSeparable (T.map (IsScalarTower.toAlgHom S E L)) (algebraMap E L y) := by
  let f := IsScalarTower.toAlgHom S E L
  let a := (f.comp T.val).codRestrict (T.map f).toSubalgebra (fun z => ⟨z,z.property,rfl⟩)
  let _ := a.toAlgebra
  let _ : IsScalarTower T (T.map f) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g := IsScalarTower.toAlgHom T E L
  exact (hy.map g g.injective).tower_top (T.map f)

theorem map_separating (x : E) [Algebra.IsSeparable S⟮x⟯ E] (y : E) :
    IsSeparable S⟮algebraMap E L x⟯ (algebraMap E L y) := by
  have h := map_separable (L := L) S⟮x⟯ y (Algebra.IsSeparable.isSeparable _ _)
  rw [adjoin_map,Set.image_singleton] at h
  exact h

variable [Algebra K E] [Algebra K L] [IsScalarTower K E L]

theorem marked_map (x : E) (c : I → S) :
    (markedField K x c).map (IsScalarTower.toAlgHom K E L) =
      markedField K (algebraMap E L x) c := by
  rw [markedField,markedField,adjoin_map,Set.image_insert_eq,← Set.range_comp]
  congr 2
  apply congrArg Set.range
  funext i
  exact (IsScalarTower.algebraMap_apply S E L (c i)).symm

end

/-! ## A uniform lower bound for a residue of a Galois function field -/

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

end

/-! ## Degree of an extension of the constants in a fixed coordinate -/

open Module IntermediateField TauCeti
variable {F S E : Type*} [Field F] [Field S] [Field E]
  [Algebra F S] [Algebra S E] [Algebra F E] [IsScalarTower F S E]
  {x : E}

section
open scoped RatFunc
attribute [local instance] Polynomial.algebra
attribute [-instance] RatFunc.instSMulOfFractionRingPolynomial

set_option backward.isDefEq.respectTransparency false in
theorem degree_over_constant_subfield (F : Type*) [Field F]
    [Algebra F S] [Algebra F E] [IsScalarTower F S E] [FiniteDimensional F S]
    (hx : Transcendental S x) :
    finrank F⟮x⟯ E = finrank F S * finrank S⟮x⟯ E := by
  let _ := ratFuncAlgebraOfTranscendental hx
  have _ := isScalarTower_ratFuncAlgebraOfTranscendental hx
  let _ := ((algebraMap (RatFunc S) E).comp (algebraMap (RatFunc F) (RatFunc S))).toAlgebra
  have _ : IsScalarTower (RatFunc F) (RatFunc S) E := IsScalarTower.of_algebraMap_eq (R := RatFunc F) (S := RatFunc S) (A := E) fun _ => rfl
  have _ : IsScalarTower F (RatFunc F) E := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    rw [IsScalarTower.algebraMap_apply F S E,
      IsScalarTower.algebraMap_apply (RatFunc F) (RatFunc S) E,map_rat_C,
      ← IsScalarTower.algebraMap_apply S (RatFunc S) E]
  have hF : algebraMap (RatFunc F) E RatFunc.X = x := by
    rw [IsScalarTower.algebraMap_apply (RatFunc F) (RatFunc S) E,map_rat_X,
      algebraMap_ratFuncAlgebraOfTranscendental_X hx]
  have hf := finrank_adjoin_algebraMap_X (k := F) (F := E)
  have hs := finrank_adjoin_algebraMap_X (k := S) (F := E)
  rw [hF] at hf
  rw [algebraMap_ratFuncAlgebraOfTranscendental_X hx] at hs
  rw [hf,hs,← finrank_mul_finrank (RatFunc F) (RatFunc S) E,RatFunc.finrank_ratFunc_ratFunc]

end

/-! ## Separable label fields contribute no loss to the genus bound -/

variable {κ J : Type*} [Field κ] [Algebra κ F] [Algebra κ E] [IsScalarTower κ F E]
    [FiniteDimensional F S] {c : J → S}

theorem label_bound (F : Type*) [Field F] [Algebra F S] [Algebra F E] [Algebra κ F]
    [IsScalarTower κ F E] [IsScalarTower F S E] [FiniteDimensional F S]
    {p h d : ℕ} (hx : Transcendental S x)
    (hs : ∀ y, IsSeparable (markedField κ x c) (algebraMap F E y))
    (hd : ∀ j : ℕ, p^j ∣ finrank F S * finrank S⟮x⟯ E * d → j ≤ h) :
    LabelBound κ x c p h d := by
  let B := markedField κ x c
  let M := (separableClosure B E).toSubfield
  have hm : F⟮x⟯.toSubfield ≤ M := by
    apply adjoin_le_subfield
    · rintro _ ⟨y,rfl⟩
      exact hs y
    · apply Set.singleton_subset_iff.mpr
      have hb : x ∈ B := subset_adjoin _ _ (Set.mem_insert _ _)
      exact (isSeparable_algebraMap (F := B) (K := E) (⟨x,hb⟩ : B))
  refine ⟨F⟮x⟯.restrictScalars κ,fun y => hm y.property,?_⟩
  change ∀ j, p^j ∣ finrank F⟮x⟯ E * d → j ≤ h
  rwa [degree_over_constant_subfield F hx]

end AWC.Curve
