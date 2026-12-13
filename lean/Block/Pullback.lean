module

public import Block.Powers

/-! # Compatibility of the local test with extension of constants -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u
variable {K C B E U V : Type} [Field K] [Field C] [Field B] [Field E] [Field U] [Field V]
variable [Algebra B E] [Algebra B U] [Algebra B V] [Algebra E V] [Algebra U V]
    [IsScalarTower B E V] [IsScalarTower B U V]
    [Algebra K C] [Algebra K U] [Algebra K V] [Algebra C E] [Algebra C V]
    [IsScalarTower K C V] [IsScalarTower K U V] [IsScalarTower C E V] [IsAlgClosed C]
variable [FiniteDimensional B U] [IsGalois B U] [FiniteDimensional E V] [IsGalois E V]
variable [Algebra K B] [Algebra K E] [IsScalarTower K B E] [IsScalarTower K C E]
    [IsScalarTower K B U] [CharZero K] [Algebra.IsAlgebraic K C]
variable {m : ℕ} {z : K} {c : ℤ} {W : Place C V} {g : Gal(V/E)}
    {he : constantCompositum B C E = ⊤} {hv : constantCompositum U C V = ⊤}

variable [Algebra.IsIntegral U V]

omit [IsScalarTower K B U] in
theorem response_pull (he : constantCompositum B C E = ⊤) (hv : constantCompositum U C V = ⊤)
    (hg : g ∈ inertia E W) (hm : m ≠ 0) :
    Response (W.restrict K U) (geometricEquiv (K:=K) he hv g).val m z c ↔
      Response W g m (algebraMap K C z) c := by
  let _ := isSeparable_of_constantCompositum_eq_top (k:=K) he
  have hu := Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k:=K) hv W
  have heq : Place.ramificationIdx E W = Place.ramificationIdx B (W.restrict K U) := by
    have e := Place.ramificationIdx_restrict_mul (F₀:=B) (F₁:=U) (k₁:=K) W
    rw [hu,one_mul,Place.ramificationIdx_restrict_mul (F₁:=E) (k₁:=C),
      Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k:=K) he,mul_one] at e
    exact e
  have ho (y : U) : W.ord (algebraMap U V y) = (W.restrict K U).ord y := by
    rw [Place.ord_algebraMap_restrict K U,hu,Nat.cast_one,one_mul]
  have hh (y : U) :
      (W.restrict K U).valuation ((geometricEquiv (K:=K) he hv g).val y / y -
        algebraMap K U z) < 1 ↔
      W.valuation (g (algebraMap U V y) / algebraMap U V y - algebraMap C V (algebraMap K C z)) < 1 := by
    rw [← ((Place.restrict_eq_iff_isEquiv_comap K U W _).mp rfl).lt_one_iff_lt_one,
      Valuation.comap_apply,map_sub,map_div₀,
      show algebraMap U V ((geometricEquiv (K:=K) he hv g).val y) = _ from
        pull_apply (K:=K) (C:=C) (B:=B) g y,
      ← IsScalarTower.algebraMap_apply K U V,← IsScalarTower.algebraMap_apply K C V]
  constructor
  · rintro ⟨y,hy,h,r⟩
    exact ⟨algebraMap U V y,(map_ne_zero _).mpr hy,by rw [ho,heq,h],(hh y).mp r⟩
  intro hr
  obtain ⟨x,_,hx,_⟩ := id hr
  obtain ⟨y,hy,hy'⟩ := ord_nonzero (W.restrict K U) (W.ord x)
  refine ⟨y,hy,by rw [hy',hx,heq],(hh y).mpr ?_⟩
  exact hr.test hg hm ((map_ne_zero _).mpr hy) (by rw [ho,hy',hx])

end AWC.Block.Marked
