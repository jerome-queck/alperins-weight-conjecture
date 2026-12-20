-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.SectionComparison
public import AWC.OrbitSections
public import AWC.SeparateValuations

/-!
# Specialization of sections on a Galois cover

All residue fields in the orbit are identified with one field L over E.
On the base we need only upper bounds for poles and preservation of zeros.
No hypotheses on the reduction of the total cover are used.
-/

@[expose] public section
noncomputable section
namespace AWC.Curve

section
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

structure Compatible (P : Places v w S (fun _ => L)) (r : Reduction u E) : Prop where
  over : ∀ i b, w i (algebraMap B Y b) = u b
  restrict : ∀ i b, u b ≤ 1 → (P.res i).red (algebraMap B Y b) = algebraMap E L (r.red b)
  orbit : ∀ i (g : Gal(Y/B)), ∃ j, ∀ y, w i (g y) = w j y

def BaseFits (r : Reduction u E) (D : Divisor K B) (d : Divisor S E)
    (A : Finset (Place K B)) (a : Finset (Place S E)) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ b ∈ riemannRochSpace (n • D - ofFinset A), u b ≤ 1 →
    r.red b ∈ riemannRochSpace (n • d - ofFinset a)

variable {P : Places v w S (fun _ => L)} {r : Reduction u E}
    {D : Divisor K B} {d : Divisor S E}
    {A : Finset (Place K B)} {a : Finset (Place S E)}
    [IsGalois B Y]

theorem Compatible.specialize (hr : Compatible P r)
    (hY : IsFunctionField K Y) (hL : IsFunctionField C L) (hb : BaseFits r D d A a) :
    P.InSpace (riemannRochSpace (pull K Y D A)) (fun _ => sections S (pull C L d a)) := by
  classical
  let _ := Fintype.ofFinite Gal(Y/B)
  intro y hy i
  let f := conjugates B y.val
  have hi (g : Gal(Y/B)) : w i (f g) ≤ 1 := by
    obtain ⟨j,hj⟩ := hr.orbit i g
    exact (hj _).trans_le (hy j)
  apply root_space (Divisor.conorm C L d) (fibre C L a)
    (z := (P.res i).red ∘ f) ⟨1,rfl⟩
  intro k hk
  have hk' := (Finset.mem_erase.mp hk).1
  obtain ⟨b,he,hs⟩ := orbit_section hY D A y.property hk'
  have hv : u b ≤ 1 := by rw [← hr.over i,he]; exact sym_integral hi k
  have hm := (pull_mem hL _ _ _).mpr (hb k hk' b hs hv)
  rw [pull,map_nsmul] at hm
  rw [← (P.res i).sym hi k,← he,hr.restrict i b hv]
  exact hm

end

/-! ## Uniform pole attainment on sufficiently large multiples -/

section
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]

section
open WeilDivisor

theorem place_degree_pos (hf : IsFunctionField C L) (P : Place C L) : 0 < P.degree := by
  let _ := P.finiteDimensional_residueField hf
  rw [Place.degree_eq_finrank]
  exact finrank_pos (R := C) (M := P.ResidueField)

def Attained (D : Divisor C L) : Prop :=
  ∀ P : Place C L, ∃ y ∈ riemannRochSpace D, y ≠ 0 ∧ P.ord y = -D.coeff P

theorem attained_eventual (hf : IsFunctionField C L) (hc : IsIntegrallyClosedIn C L)
    {D : Divisor C L} (hd : 0 ≤ D) (hp : 0 < Divisor.degree D) :
    ∃ M : ℕ, ∀ n ≥ M, Attained (n • D) := by
  obtain ⟨m,hm⟩ := exists_forall_dim_eq_degree_add_one_sub_genus hf hc
  refine ⟨m.toNat+1,fun n hn P => ?_⟩
  by_cases h : D.coeff P = 0
  · refine ⟨1,one_mem_riemannRochSpace_iff.mpr (nsmul_nonneg hd n),one_ne_zero,?_⟩
    rw [P.ord_one,coeff_nsmul,h,mul_zero,neg_zero]
  have he := Divisor.degree_le_degree_of_coeff_ne_zero hd h
  have hl : m ≤ Divisor.degree (n • D - ofPoint P) := by
    rw [Divisor.degree_sub,Divisor.degree_ofPoint,degree_scale]
    have hu : (n:ℤ)-1 ≤ ((n:ℤ)-1) * Divisor.degree D := by
      simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ Divisor.degree D by omega)
        (show (0:ℤ) ≤ n-1 by omega)
    have : m ≤ (n:ℤ)-1 := by omega
    linarith
  have hp' := place_degree_pos hf P
  have hh := hm (n • D - ofPoint P) hl
  rw [Divisor.degree_sub,Divisor.degree_ofPoint] at hl hh
  have hm' := hm (n • D) (by omega)
  have hnle : ¬ riemannRochSpace (n • D) ≤ riemannRochSpace (n • D - ofPoint P) := by
    intro hle
    let _ := finiteDimensional_riemannRochSpace hf (n • D - ofPoint P)
    have he' : (n • D).dim ≤ (n • D - ofPoint P).dim := by
      rw [Divisor.dim_def,Divisor.dim_def]; exact Submodule.finrank_mono hle
    omega
  obtain ⟨y,hy,hno⟩ := Set.not_subset.mp hnle
  refine ⟨y,hy,?_,Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hy hno⟩
  rintro rfl
  exact hno (Submodule.zero_mem _)

theorem Attained.mult {D : Divisor C L} (h : Attained D) (x : L)
    (hm : ∀ y ∈ riemannRochSpace D, x*y ∈ riemannRochSpace (D+D)) :
    x ∈ riemannRochSpace D := by
  by_cases hx : x = 0
  · rw [hx]; exact Submodule.zero_mem _
  apply (mem_riemannRochSpace_iff_neg_le_ord hx).mpr
  intro P
  obtain ⟨y,hy,h₀,he⟩ := h P
  have ht := (mem_riemannRochSpace_iff_neg_le_ord (mul_ne_zero hx h₀)).mp (hm y hy) P
  rw [coeff_add,P.ord_mul hx h₀,he] at ht
  omega

end

/-! ## The eventual dimension formula for sections vanishing over a set of marks -/

variable {S : Type*} [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
variable {E : Type*} [Field E] [Algebra S E] [Algebra E L] [IsScalarTower S E L]
open WeilDivisor
variable [FiniteDimensional E L]

open Filter
variable [FiniteDimensional S C]

theorem pull_positive (hE : IsFunctionField S E) {D : Divisor S E} (hd : 0 < Divisor.degree D) :
    0 < Divisor.degree (Divisor.conorm C L D) := by
  have hp := Divisor.finrank_mul_degree_conorm C L hE D
  have he : 0 < (finrank E L:ℤ) := by exact_mod_cast (finrank_pos (R := E) (M := L))
  exact pos_of_mul_pos_right (hp.symm ▸ mul_pos he hd) (Int.natCast_nonneg _)

omit [FiniteDimensional S C] in
theorem pull_empty (D : Divisor S E) : pull C L D ∅ = Divisor.conorm C L D := by
  have he : fibre C L (∅ : Finset (Place S E)) = ∅ := by ext; simp [mem_fibre]
  rw [pull,he,ofFinset_empty,sub_zero]

theorem growth (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (hl : IsIntegrallyClosedIn C L) {D : Divisor S E} (hd : 0 < Divisor.degree D)
    (A : Finset (Place S E)) :
    ∀ᶠ n : ℕ in atTop,
      2 * (finrank S (sections S (pull C L (n • D) A)) : ℤ) =
        2*n*Divisor.degree D*finrank E L - nu S C L - 2*reducedDegree S (fibre C L A) := by
  let T := ofFinset (fibre C L A)
  let B := Divisor.conorm C L D
  have hb : 0 < Divisor.degree B := pull_positive hE hd
  obtain ⟨m,hm⟩ := exists_forall_dim_eq_degree_add_one_sub_genus hL hl
  filter_upwards [eventually_ge_atTop (m + Divisor.degree T).toNat] with n hn
  have hi : m ≤ Divisor.degree (pull C L (n • D) A) := by
    have h : (n:ℤ) ≤ n * Divisor.degree B := by
      simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ Divisor.degree B by omega)
        (Int.natCast_nonneg n)
    rw [pull,map_nsmul,Divisor.degree_sub,degree_scale]
    change m ≤ n * Divisor.degree B - Divisor.degree T
    omega
  rw [section_dim,Nat.cast_mul,hm _ hi,pull,map_nsmul,Divisor.degree_sub,degree_scale,nu,
    reducedDegree]
  have h := Divisor.finrank_mul_degree_conorm C L hE D
  linarith only [congrArg (fun z : ℤ => z*(n:ℤ)) h]

theorem growth_plain (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (hl : IsIntegrallyClosedIn C L) {D : Divisor S E} (hd : 0 < Divisor.degree D) :
    ∀ᶠ n : ℕ in atTop,
      2 * (finrank S (sections S (n • Divisor.conorm C L D)) : ℤ) =
        2*n*Divisor.degree D*finrank E L - nu S C L := by
  filter_upwards [growth hE hL hl hd ∅] with n hn
  have he : fibre C L (∅ : Finset (Place S E)) = ∅ := by ext; simp [mem_fibre]
  rw [pull_empty,map_nsmul] at hn
  simpa only [he,reducedDegree,ofFinset_empty,map_zero,mul_zero,
    sub_zero] using hn

end

/-! ## Section comparisons along an orbit of prolongations -/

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

def Carries (r : Reduction u E) (D : Divisor K B) (d : Divisor S E)
    (A : Finset (Place K B)) (a : Finset (Place S E)) : Prop :=
  ∀ᶠ n : ℕ in atTop, BaseFits r (n • D) (n • d) A a

structure Specialization (P : Places v w S (fun _ => L)) (r : Reduction u E)
    (C : Type*) [Field C] [Algebra C L] (D : Divisor K B) (d : Divisor S E) : Prop where
  compat : Compatible P r
  hB : IsFunctionField K B
  hY : IsFunctionField K Y
  hE : IsFunctionField S E
  hL : IsFunctionField C L
  hy : IsIntegrallyClosedIn K Y
  hl : IsIntegrallyClosedIn C L
  generic : 0 ≤ D
  special : 0 ≤ d
  positive : 0 < Divisor.degree D
  degree : Divisor.degree d = Divisor.degree D
  plain : Carries r D d ∅ ∅
  onto : Function.Surjective v
  spherical : Spherical v

open Filter
variable [IsGalois B Y] [Fintype I] [Nonempty I]
    {P : Places v w S (fun _ => L)} {r : Reduction u E}
    {D : Divisor K B} {d : Divisor S E}
    {A : Finset (Place K B)} {a : Finset (Place S E)}

namespace Specialization
variable (H : Specialization P r C D d)

include H

theorem compare_any {D' : Divisor K B} {d' : Divisor S E} (hb : BaseFits r D' d' A a) :
    finrank K (riemannRochSpace (pull K Y D' A)) ≤
      Fintype.card I * finrank S (sections S (pull C L d' a)) := by
  let _ := finiteDimensional_riemannRochSpace H.hY (pull K Y D' A)
  let _ := finite_sections S H.hL (pull C L d' a)
  have h := H.compat.specialize H.hY H.hL hb
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using
    h.comparison H.onto H.spherical

theorem asymptotic (hb : Carries r D d A a) :
    ∀ᶠ n : ℕ in atTop,
      2*n*Divisor.degree D*finrank B Y - nu K K Y - 2*reducedDegree K (fibre K Y A) ≤
        (Fintype.card I:ℤ)*(2*n*Divisor.degree D*finrank E L - nu S C L -
          2*reducedDegree S (fibre C L a)) := by
  filter_upwards [hb,growth H.hB H.hY H.hy H.positive A,
    growth H.hE H.hL H.hl (D := d) (H.degree.symm ▸ H.positive) a] with n hn hg hs
  rw [H.degree] at hs
  rw [← hg,← hs,mul_left_comm (Fintype.card I:ℤ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact_mod_cast H.compare_any hn

end Specialization

end AWC.Curve
