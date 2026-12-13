module

public import AWC.LastReduction
public import AWC.ParameterDegree

/-! # A cyclic motion of parameters with a fixed last residue map -/

@[expose] public section
noncomputable section
namespace AWC.LexField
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
  let τ : Gal(L/κ) := { g with commutes' := hgκ }
  refine ⟨τ,s,hg,hg',fun x hx => ?_⟩
  let c := s.red x
  have hl := (s.toReduction.eq hx (s.bound c)).mp (s.constants c).symm
  have ht : w (g x-algebraMap κ L c) < 1 := by
    rw [← hgκ c,← map_sub,hg'];exact hl
  exact ((s.toReduction.eq ((hg' x).trans_le hx) (s.bound c)).mpr ht |>.trans
    (s.constants c)).symm

end AWC.LexField
