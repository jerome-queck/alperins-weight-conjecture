module

public import AWC.MatchConjugates
public import AWC.UltraClosed
public import AWC.IndexDivisor

/-! # Prolonging isometries to the algebraic closure -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Function Polynomial
variable {K L Γ : Type*} [Field K] [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ] {w t : Valuation L Γ}

open Filter Curve

theorem conjugate_normal [Normal K L]
    (ht : ∀ a, w (algebraMap K L a) = t (algebraMap K L a)) :
    ∃ g : Gal(L/K), ∀ x, w (g x) = t x := by
  classical
  choose g hg using match_conjugates ht
  let u := Ultrafilter.of (atTop : Filter (Finset L))
  let F := (u : Filter (Finset L))
  have he (x : L) : ∃ y, ∀ᶠ s in F, g s x = y := by
    let B := Set.range (fun σ : Gal(L/K) => σ x)
    have _ : Finite B := (finite_conjugates K x).to_subtype
    have hh : ∀ᶠ s in F, ∃ b : B, g s x = b.val :=
      Eventually.of_forall fun s => ⟨⟨_,g s,rfl⟩,rfl⟩
    obtain ⟨b,hb⟩ := (Ultrafilter.eventually_exists_iff (f := u)).mp hh
    exact ⟨b.val,hb⟩
  choose f hf using he
  let σ : L →ₐ[K] L :=
    { toFun := f
      map_zero' := by obtain ⟨s,hs⟩ := (hf 0).exists;rw [← hs,map_zero]
      map_one' := by obtain ⟨s,hs⟩ := (hf 1).exists;rw [← hs,map_one]
      map_add' x y := by
        obtain ⟨s,h,hx,hy⟩ := ((hf (x+y)).and ((hf x).and (hf y))).exists
        rw [← h,← hx,← hy,map_add]
      map_mul' x y := by
        obtain ⟨s,h,hx,hy⟩ := ((hf (x*y)).and ((hf x).and (hf y))).exists
        rw [← h,← hx,← hy,map_mul]
      commutes' b := by obtain ⟨s,hs⟩ := (hf (algebraMap K L b)).exists;rw [← hs,(g s).commutes] }
  refine ⟨AlgEquiv.ofBijective σ (Algebra.IsAlgebraic.algHom_bijective₂ σ σ).1,fun x => ?_⟩
  have hh : ∀ᶠ s in F, {x} ≤ s :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  obtain ⟨s,hs,hh⟩ := ((hf x).and hh).exists
  change w (f x) = _
  rw [← hs]
  exact hg s _ (hh (Finset.mem_singleton_self x))

theorem closure_motion [IsAlgClosure K L] {δ : K ≃+* K} (w : Valuation L Γ)
    (h : ∀ x, w (algebraMap K L (δ x)) = w (algebraMap K L x)) :
    ∃ τ : L ≃+* L, Extends τ δ ∧ ∀ x, w (τ x) = w x := by
  let f := IsAlgClosure.equivOfEquiv L L δ
  have he : Extends f δ := IsAlgClosure.equivOfEquiv_algebraMap L L δ
  obtain ⟨g,hg⟩ := conjugate_normal (w := w.comap f.toRingHom) (t := w) (K := K)
    (fun x => (congrArg w (he x)).trans (h x))
  exact ⟨g.toRingEquiv.trans f,fun b => by
    change f (g (algebraMap K L b)) = _
    rw [g.commutes,he],hg⟩

end AWC.Valued
