-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.MatchConjugates
public import AWC.UnitTimes
public import AWC.IndexDivisor

/-! # Prolonging isometries to the algebraic closure -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Function Polynomial
variable {K L Γ : Type*} [Field K] [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ] {w t : Valuation L Γ}

section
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

end

/-! ## Last residue fields under algebraic extension -/

variable {S T : Type*} [Field S] [Field T] [Algebra S T]
    {v : Valuation K Γ} {r : Reduction v S} {s : Reduction w T}

theorem Prolongation.algebraic [Algebra.IsAlgebraic K L] (P : Prolongation r s) :
    Algebra.IsAlgebraic S T := by
  constructor
  intro y
  obtain ⟨x,rfl⟩ := s.hom_surjective y
  obtain ⟨g,hg,he⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x.val
  obtain ⟨a,f,ha,rfl,_,hf⟩ := r.normalize hg
  rw [map_mul,aeval_C,mul_eq_zero] at he
  have ht := he.resolve_left ((map_ne_zero_iff _ (algebraMap K L).injective).mpr ha)
  have hz : (f.map P.inclusion).eval x = 0 := w.valuationSubring.subtype_injective
    (by rw [map_zero,P.eval_val];exact ht)
  exact ⟨_,hf,by rw [← P.eval_res,hz,map_zero]⟩

structure FinalResidue (S : Type*) [Field S] [Algebra S K] (v : Valuation K Γ)
    extends Reduction v S where
  bound : ∀ c, v (algebraMap S K c) ≤ 1
  constants : ∀ c, red (algebraMap S K c) = c

section
variable [Algebra S K]
theorem final_of_dense (S : Type*) [Field S] [Algebra S K] (v : Valuation K Γ)
    (h : ∀ c, v (algebraMap S K c) ≤ 1)
    (hs : ∀ x, v x ≤ 1 → ∃ c : S, v (x-algebraMap S K c) < 1) :
    Nonempty (FinalResidue S v) := by
  let r := Reduction.canonical v
  let f : S →+* Reduction.Residue v :=
    { toFun c := r.red (algebraMap S K c)
      map_one' := by rw [map_one,r.one]
      map_zero' := by rw [map_zero,r.at_zero]
      map_add' x y := by rw [map_add,r.add (h x) (h y)]
      map_mul' x y := by rw [map_mul,r.mul (h x) (h y)] }
  have hb : Bijective f := by
    refine ⟨f.injective,fun y => ?_⟩
    obtain ⟨x,hx,rfl⟩ := r.onto y
    obtain ⟨c,hc⟩ := hs x hx
    exact ⟨c,((r.eq hx (h c)).mpr hc).symm⟩
  let e := RingEquiv.ofBijective f hb
  exact ⟨r.change e.symm,h,fun c => e.symm_apply_apply c⟩

variable [Algebra S L] [IsScalarTower S K L]

theorem FinalResidue.extend [Algebra.IsAlgebraic K L] [IsAlgClosed S]
    (r : FinalResidue S v) (hw : ∀ x, w (algebraMap K L x) = v x) :
    Nonempty (FinalResidue S w) := by
  let s := Reduction.canonical w
  obtain ⟨f,hf⟩ := reduce_map r.toReduction s (algebraMap K L) hw
  let _ := f.toAlgebra
  have P : Prolongation r.toReduction s := ⟨hw,fun b hb => (hf _ hb).symm⟩
  let _ := P.algebraic
  let e := RingEquiv.ofBijective f (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := S))
  refine ⟨s.change e.symm,fun c => ?_,fun c => ?_⟩
  · rw [IsScalarTower.algebraMap_apply S K L,hw];exact r.bound c
  · change e.symm (s.red _) = c
    rw [IsScalarTower.algebraMap_apply S K L,← hf _ (r.bound c),r.constants]
    exact e.symm_apply_apply _

end

end AWC.Valued
