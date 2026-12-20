-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.LastReduction
public import AWC.SphericalCardinal
public import AWC.RationalDegree
public import Mathlib.Algebra.MvPolynomial.Cardinal

/-! # A cyclic motion of parameters with a fixed last residue map -/

@[expose] public section
noncomputable section
namespace AWC.LexField

section
open Function MonomialOrder MvPolynomial
variable {κ : Type*} [Field κ] {n p s : ℕ}

open AWC.Valued AWC.Curve Valuation.HasExtension

theorem last_motion [IsAlgClosed κ] {L : Type*}
    [Field L] [Algebra κ L] [Algebra (F n κ) L] [IsScalarTower κ (F n κ) L]
    [IsAlgClosure (F n κ) L] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation L Γ) [(v (Fin n) κ).HasExtension w] {δ : Gal(F n κ/κ)}
    (hd : ∀ x, δ x = change n κ x) :
    ∃ (τ : Gal(L/κ)) (r : FinalResidue κ w), Extends τ.toRingEquiv δ.toRingEquiv ∧
      Lifts r.toReduction τ.toRingEquiv (RingEquiv.refl κ) := by
  let u := v (Fin n) κ
  let t := w.comap (algebraMap (F n κ) L)
  have hb (c : κ) : t (algebraMap κ (F n κ) c) ≤ 1 := by
    apply (val_map_le_one_iff u w _).mpr
    by_cases h : c = 0
    · simp [h]
    exact (v_constant h).le
  have hs (x : F n κ) (hx : t x ≤ 1) :
      ∃ c : κ, t (x-algebraMap κ (F n κ) c) < 1 := by
    obtain ⟨c,hc⟩ := last_residue x ((val_map_le_one_iff u w _).mp hx)
    exact ⟨c,(val_map_lt_one_iff u w _).mpr hc⟩
  obtain ⟨r⟩ := final_of_dense κ t hb hs
  obtain ⟨s⟩ := r.extend (w := w) (fun _ => rfl)
  have hv (x : F n κ) : w (algebraMap (F n κ) L (δ x)) = w (algebraMap (F n κ) L x) := by
    rw [val_map_eq_iff u w,hd]
    exact change_isometry x
  obtain ⟨g,hg,hg'⟩ := closure_motion (δ := δ.toRingEquiv) w hv
  have hgκ (c : κ) : g (algebraMap κ L c) = algebraMap κ L c := by
    rw [IsScalarTower.algebraMap_apply κ (F n κ) L,hg]
    exact congrArg _ (δ.commutes c)
  let τ : Gal(L/κ) := AlgEquiv.ofCommutes g hgκ
  refine ⟨τ,s,hg,hg',fun x hx => ?_⟩
  let c := s.red x
  have hl := (s.toReduction.eq hx (s.bound c)).mp (s.constants c).symm
  have ht : w (g x-algebraMap κ L c) < 1 := by
    rw [← hgκ c,← map_sub,hg'];exact hl
  exact ((s.toReduction.eq ((hg' x).trans_le hx) (s.bound c)).mpr ht |>.trans
    (s.constants c)).symm

end

/-! ## A parameter orbit, with all coordinates specialising to a chosen value -/

open AWC.Valued AWC.Curve Function Cardinal

theorem countable (n : ℕ) (κ : Type) [Field κ] [Countable κ] : Countable (F n κ) := by
  have _ : Countable (R n κ) := mk_le_aleph0_iff.mp (MvPolynomial.cardinalMk_le_max.trans
    (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl))
  let g : R n κ × R n κ → F n κ := fun b => incl n κ b.1 / incl n κ b.2
  have h : Surjective g := fun x => by
    obtain ⟨a,b,_,he⟩ := IsFractionRing.div_surjective (R n κ) x
    exact ⟨(a,b),he⟩
  exact h.countable

structure Parameters (κ D L Γ : Type) [Field κ] [Field D] [Field L]
    [Algebra κ D] [Algebra D L] [Algebra κ L] [LinearOrderedCommGroupWithZero Γ]
    (a : κ) (n : ℕ) where
  w : Valuation L Γ
  r : FinalResidue κ w
  τ : Gal(L/κ)
  δ : Gal(D/κ)
  z : D
  ne : z ≠ algebraMap κ D a
  close : w (algebraMap D L z - algebraMap κ L a) < 1
  period : δ^n = 1
  over : Extends τ.toRingEquiv δ.toRingEquiv
  motion : Lifts r.toReduction τ.toRingEquiv (RingEquiv.refl κ)
  spans : ∀ B : Subfield D, (∀ c, algebraMap κ D c ∈ B) →
    (∀ i : Fin n, (δ^i.val) z ∈ B) → ∀ x, x ∈ B

theorem parameters {κ : Type} [Field κ] [IsAlgClosed κ] [Countable κ]
    {p : ℕ} [Fact p.Prime] [CharP κ p] (s : ℕ) (a : κ) :
    ∃ (D L Γ : Type) (_ : Field D) (_ : Field L) (_ : LinearOrderedCommGroupWithZero Γ)
      (_ : Algebra κ D) (_ : Algebra D L) (_ : Algebra κ L) (_ : IsScalarTower κ D L)
      (_ : IsAlgClosure D L) (_ : CharP D p),
      Countable L ∧ (∀ b : ℕ, powerDegree D p b = (p^b)^(p^s)) ∧
        Nonempty (Parameters κ D L Γ a (p^s)) := by
  let n := p^s
  have hn : 0 < n := pow_pos (Fact.out : p.Prime).pos s
  let D := F n κ
  let L := AlgebraicClosure D
  let _ := countable n κ
  let _ := charP_of_injective_algebraMap (algebraMap κ D).injective p
  let _ : PerfectRing κ p := inferInstance
  obtain ⟨δ,hd,hd'⟩ := motion κ (n := n) (p := p) (s := s) rfl
  obtain ⟨R,hr⟩ := extend_ring (v (Fin n) κ) L
  obtain ⟨τ,r,hτ,ht⟩ := last_motion R.valuation hd'
  refine ⟨D,L,_,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,countable_algebraic D L,
    fun b => parameter_degree n b,⟨R.valuation,r,τ,δ,seed n a,?_,?_,hd,hτ,ht,?_⟩⟩
  · intro h
    have he := add_left_cancel (h.trans (add_zero _).symm)
    have hz : incl n κ (param n 0) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (by
        rw [param,dite_eq_left hn];exact MvPolynomial.X_ne_zero _)
    exact inv_ne_zero hz he
  · rw [IsScalarTower.algebraMap_apply κ D L,← map_sub]
    exact (Valuation.HasExtension.val_map_lt_one_iff _ _ _).mpr (seed_residue hn a)
  · exact fun B => orbit_generates (RingHom.id D) B hd hd' hn a

end AWC.LexField
