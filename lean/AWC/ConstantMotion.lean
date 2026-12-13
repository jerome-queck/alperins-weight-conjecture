module

public import AWC.GaussTranslation
public import AWC.LiftCyclic

/-! # The residue action on a finite extension of the constant field -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve AWC.Valued AWC.Curve TauCeti
open Module Function
open scoped WeierstrassCurve
variable {F K R κ T S Γ : Type} [Field F] [Field K] [Field R] [Field κ] [Field T] [Field S]
    [LinearOrderedCommGroupWithZero Γ] [Algebra F K] [Algebra K R] [Algebra F R]
    [IsScalarTower F K R] [Algebra κ T] [Algebra T S] [Algebra κ S] [IsScalarTower κ T S]
    {t : Valuation F Γ} {a : Reduction t κ} {v : Valuation K Γ} {q : Reduction v T}
    {w : Valuation R Γ} {r : Reduction w S}
    {β : Gal(K/F)} {δ : Gal(T/κ)} {σ : Gal(R/F)} {ρ : Gal(S/κ)}
    {n i j p b d : ℕ}

omit [IsScalarTower F K R] [IsScalarTower κ T S] in
theorem lifts_pow (h : Lifts q β.toRingEquiv δ.toRingEquiv) (j : ℕ) :
    Lifts q (β^j).toRingEquiv (δ^j).toRingEquiv := by
  induction j with
  | zero => exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  | succ j ih =>
    rw [pow_succ',pow_succ']
    constructor
    · intro x
      change v (β ((β^j) x)) = _
      exact (h.val _).trans (ih.val _)
    · intro x hx
      change δ ((δ^j) _) = q.red (β ((β^j) x))
      exact (congrArg δ (ih.red x hx)).trans (h.red _ ((ih.val _).trans_le hx))

omit [IsScalarTower F K R] [IsScalarTower κ T S] in
theorem finite_extension [FiniteDimensional T S] (h : Extends ρ.toRingEquiv (δ^j).toRingEquiv)
    (hn : 0 < n) (he : δ^n = 1) : IsOfFinOrder ρ := by
  have he' : (δ^j)^n = 1 := by rw [← pow_mul,mul_comm,pow_mul,he,one_pow]
  let f : Gal(T/κ) →* (T ≃+* T) := ⟨⟨AlgEquiv.toRingEquiv,rfl⟩,fun _ _ => rfl⟩
  have hh : IsOfFinOrder (δ^j).toRingEquiv :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,show f (δ^j)^n = 1 by rw [← map_pow,he',map_one]⟩
  obtain ⟨k,hk,hk'⟩ := isOfFinOrder_iff_pow_eq_one.mp (h.finite hh)
  have heq : (ρ^k).toRingEquiv = ρ.toRingEquiv^k :=
    map_pow (show Gal(S/κ) →* (S ≃+* S) from
        ⟨⟨AlgEquiv.toRingEquiv,rfl⟩,fun _ _ => rfl⟩) _ _
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,AlgEquiv.ext fun x =>
    DFunLike.congr_fun (heq.trans hk') x⟩

omit [IsScalarTower F K R] in
theorem motion_over [FiniteDimensional K R] (hv : Complete v)
    (o : Prolongation q r) (h : Lifts q β.toRingEquiv δ.toRingEquiv)
    (he : Extends σ.toRingEquiv (β^j).toRingEquiv) :
    ∃ ρ : Gal(S/κ), Extends ρ.toRingEquiv (δ^j).toRingEquiv ∧ Lifts r σ.toRingEquiv ρ.toRingEquiv := by
  have hl := lifts_pow h j
  have e : w.comap σ.toRingEquiv.toRingHom = w :=
    unique_extension hv.spherical hv.onto (fun x => by
      change w (σ.toRingEquiv (algebraMap K R x)) = _
      rw [he,o.over,hl.val]) o.over
  obtain ⟨f,hf⟩ := reduce_motion r σ.toRingEquiv (fun x => DFunLike.congr_fun e x)
  have hδ := o.extends_motion he hf hl
  have hc (c : κ) : f (algebraMap κ S c) = algebraMap κ S c := by
    rw [IsScalarTower.algebraMap_apply κ T S,hδ]
    exact congrArg _ ((δ^j).commutes _)
  exact ⟨{ f with commutes' := hc },hδ,hf⟩

omit [IsScalarTower F K R] [IsScalarTower κ T S] in
theorem extend_constants (q : Reduction v T) (hv : Complete v)
    (R : Type) [Field R] [Algebra K R] [FiniteDimensional K R] :
    ∃ (S : Type) (_ : Field S) (_ : Algebra T S) (w : Valuation R Γ) (r : Reduction w S),
      Prolongation q r ∧ Complete w ∧ FiniteDimensional T S ∧ finrank T S = finrank K R := by
  obtain ⟨w,hw⟩ := Valued.extend v hv.root R
  let r := Reduction.canonical w
  obtain ⟨g,hg⟩ := reduce_map q r (algebraMap K R) hw
  let _ := g.toAlgebra
  have he : Prolongation q r := ⟨hw,fun x hx => (hg _ hx).symm⟩
  exact ⟨_,inferInstance,inferInstance,w,r,he,hv.finite hw,he.finite hv.onto,
    he.degree hv.spherical hv.onto⟩

end AWC.Ell
