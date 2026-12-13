module

public import AWC.InfinitySpace
public import AWC.MixedField

/-! # All the specialization tests on the base genus-one curve -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve Polynomial AWC.Valued
open WeierstrassCurve.Affine (CoordinateRing)
open scoped Polynomial.Bivariate
variable {R S K Γ : Type} [CommRing R] [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {q : Reduction v S}

open AWC.Curve
variable {A : WeierstrassCurve K} {B : WeierstrassCurve S}
    {u : Valuation A.toAffine.FunctionField Γ}
    {r : Reduction u B.toAffine.FunctionField}


open TauCeti TauCeti.AlgebraicGeometry WeilDivisor
open Affine.Point (xCoord_some yCoord_some eq_of_coords)
variable [A.IsElliptic] [B.IsElliptic]

variable [DecidableEq K] [DecidableEq S]

def Matches (s : Special q A B) (T : Finset (Place K A.toAffine.FunctionField))
    (U : Finset (Place S B.toAffine.FunctionField)) : Prop :=
  (∀ V ∈ T, ∃ P, s.hom P ≠ 0 ∧ place P = V) ∧
    (∀ V ∈ U, ∃ P, s.hom P ≠ 0 ∧ place P ∈ T ∧ place (s.hom P) = V)

variable {s : Special q A B}
    {T : Finset (Place K A.toAffine.FunctionField)} {U : Finset (Place S B.toAffine.FunctionField)}

theorem Matches.carries (h : Matches s T U) (g : Gauss q A B r) :
    Carries r (origin A) (origin B) T U := by
  apply Filter.Eventually.of_forall
  intro n j _ x hx hv
  rw [smul_smul,mem_vanishing (M:=(j*n) • origin A) (T:=T) (by
    intro V hV
    obtain ⟨P,hp,rfl⟩ := h.1 _ hV
    exact origin_zero _ (s.nonzero.mp hp).1)] at hx
  rw [smul_smul,mem_vanishing (M:=(j*n) • origin B) (T:=U) (by
    intro V hV
    obtain ⟨P,hp,_,rfl⟩ := h.2 _ hV
    exact origin_zero _ hp)]
  obtain ⟨hb,F,G,he,he'⟩ := g.infinity hx.1 hv
  refine ⟨hb,?_⟩
  intro V hV
  obtain ⟨P,hp,ht,rfl⟩ := h.2 _ hV
  rw [← he']
  exact s.vanishes hp F G (he.symm ▸ hx.2 _ ht)

theorem Matches.labels {I : Type} [Fintype I] {P : I → A.toAffine.Point}
    {Q : I → B.toAffine.Point} (he : ∀ i, s.hom (P i) = Q i) (hn : ∀ i, Q i ≠ 0) :
    Matches s (Curve.labels (place ∘ P)) (Curve.labels (place ∘ Q)) := by
  constructor
  · intro V hV
    obtain ⟨i,rfl⟩ := mem_labels.mp hV
    exact ⟨P i,by rw [he]; exact hn i,rfl⟩
  intro V hV
  obtain ⟨i,rfl⟩ := mem_labels.mp hV
  exact ⟨P i,by rw [he]; exact hn i,mem_labels.mpr ⟨i,rfl⟩,congrArg _ (he i)⟩

theorem Matches.single {P : A.toAffine.Point} {Q : B.toAffine.Point}
    (he : s.hom P = Q) (hn : Q ≠ 0) : Matches s {place P} {place Q} := by
  subst Q
  exact ⟨fun V hV => ⟨P,hn,(Finset.mem_singleton.mp hV).symm⟩,
    fun V hV => ⟨P,hn,Finset.mem_singleton_self _,(Finset.mem_singleton.mp hV).symm⟩⟩

theorem Matches.erase (h : Matches s T U) {P : A.toAffine.Point} {Q : B.toAffine.Point}
    (he : s.hom P = Q) : Matches s (unmark T (place P)) (unmark U (place Q)) := by
  classical
  refine ⟨fun V hV => h.1 V (Finset.mem_erase.mp hV).2,?_⟩
  intro V hV
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hV
  obtain ⟨Z,hz,ht,rfl⟩ := h.2 V hm
  refine ⟨Z,hz,Finset.mem_erase.mpr ⟨?_,ht⟩,rfl⟩
  intro h'
  rw [place_inj h',he] at hne
  exact hne rfl

theorem Gauss.frame (g : Gauss q A B r) (c : Complete v) (s : Special q A B) :
    Frame q r (origin A) (origin B) := by
  have h : Matches s ∅ ∅ := by simp [Matches]
  refine ⟨g.over,A.toAffine.isFunctionField,B.toAffine.isFunctionField,ofPoint_nonneg _,
    ofPoint_nonneg _,?_,?_,h.carries g,c.onto,c.root,c.spherical⟩ <;>
    simp [origin,Divisor.degree_ofPoint,Place.degree_infinity]

end AWC.Ell
