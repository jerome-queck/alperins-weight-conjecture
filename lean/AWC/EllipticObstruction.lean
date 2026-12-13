module

public import AWC.CurveCoordinates

/-! # The genus-one obstruction specialized to Weierstrass models -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve AWC.Valued AWC.Curve TauCeti TauCeti.AlgebraicGeometry
open Module IntermediateField
open scoped WeierstrassCurve
variable {K S Γ : Type} [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {q : Reduction v S}
    {A : WeierstrassCurve K} {B : WeierstrassCurve S} [A.IsElliptic] [B.IsElliptic]
    {u : Valuation A.toAffine.FunctionField Γ}
    {r : Reduction u B.toAffine.FunctionField}

structure Branches {F D : Type} [Field F] [Field D] [Algebra F D]
    (p : ℕ) (Y : Type) [Field Y] [Algebra F Y] [Algebra D Y] [IsScalarTower F D Y]
    [FiniteDimensional D Y] (M : Finset (Place F D)) : Prop where
  outside : ∀ V : Place F Y, Place.restrict F D V ∉ M → Place.ramificationIdx D V = 1
  inside : ∀ V : Place F Y, Place.restrict F D V ∈ M → p ∣ Place.ramificationIdx D V

variable {Y : Type} [Field Y] [Algebra K Y] [Algebra A.toAffine.FunctionField Y]
    [IsScalarTower K A.toAffine.FunctionField Y] [FiniteDimensional A.toAffine.FunctionField Y]
    [IsGalois A.toAffine.FunctionField Y] [DecidableEq K] [DecidableEq S]
    {κ : Type} [Field κ] [Algebra κ B.toAffine.FunctionField]
    {p h n m : ℕ} [Fact p.Prime] [CharP S p] [ExpChar κ p] [PerfectRing κ p]
    {c : Fin n → S} {P : Fin n → A.toAffine.Point} {Q : Fin n → B.toAffine.Point}

set_option maxHeartbeats 800000 in
theorem Gauss.obstruction (g : Gauss q A B r) (hv : Complete v) (s : Special q A B)
    (hc : CoreFree p Gal(Y/A.toAffine.FunctionField)) (hy : IsIntegrallyClosedIn K Y)
    (hs : ∀ b, powerDegree S p b = (p^b)^n)
    (hd : LabelBound κ B.toAffine.genericX c p h (finrank A.toAffine.FunctionField Y))
    (hn : h < n) (hi : Function.Injective Q) (hq : ∀ i, Q i ≠ 0)
    (hx : ∀ i, (Q i).xCoord = c i) (he : ∀ i, s.hom (P i) = Q i)
    (ha : Branches p Y (labels (place ∘ P)))
    {τ : Y ≃+* Y} {σ : A.toAffine.FunctionField ≃+* A.toAffine.FunctionField}
    {ρ : B.toAffine.FunctionField ≃+* B.toAffine.FunctionField} {β : K ≃+* K} {δ : S ≃+* S}
    (hext : Extends τ σ) (hσ : Extends σ β) (hρ : Extends ρ δ)
    (hlift : Lifts r σ ρ) (hfin : IsOfFinOrder ρ)
    (hcyc : Cycles hσ (labels (place ∘ P)) m)
    (hper : ∀ V : Place S B.toAffine.FunctionField, ∀ i : ℕ, FixesPlace (ρ^i) V → m ∣ i * V.degree)
    (hm : 2*(4+h)*finrank A.toAffine.FunctionField Y < m) : False := by
  let _ := hv.char
  have _ : Algebra.IsSeparable S⟮(xUnit B : B.toAffine.FunctionField)⟯ B.toAffine.FunctionField :=
    Affine.isSeparable_adjoin_genericX B.toAffine
  let j : Fin n := ⟨h,hn⟩
  have hit : Function.Injective P := fun i k e => hi (by rw [← he,← he,e])
  have H := Matches.labels he hq
  have H' := Matches.single (he j) (hq j)
  refine (g.frame hv s).no_lift (κ:=κ) (x:=xUnit B) (c:=c) hc hy
    B.toAffine.isIntegrallyClosedIn_functionField B.toAffine.genus_functionField
    B.toAffine.transcendental_genericX (by simpa using hs) hd (by simpa using hn)
    (place ∘ Q) (place_inj.comp hi) (fun i => x_order (hq i) (hx i)) (fun i => degree_place _)
    A.toAffine.isIntegrallyClosedIn_functionField A.toAffine.genus_functionField
    (place ∘ P) (place_inj.comp hit) (fun i => degree_place _) ha.outside
    (H.carries g) j (fun V e => ha.inside _ (mem_labels.mpr ⟨j,e.symm⟩)) (H'.carries g)
    ((H.erase (he j)).carries g) hext hσ hρ hlift hfin hcyc hper ?_
  change 2*(2*finrank S⟮B.toAffine.genericX⟯ B.toAffine.FunctionField+h)*
    finrank A.toAffine.FunctionField Y < m
  rw [x_degree];exact hm

end AWC.Ell
