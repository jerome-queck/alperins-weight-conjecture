-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.LiftCyclic
public import AWC.ExcludeSymmetry

/-!
# A criterion on the base of a Galois cover

There are no hypotheses on the reduction of the total space of the cover.
-/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry AWC.Valued
variable {K B S E Γ : Type*}
    [Field K] [Field B] [Algebra K B] [Field S] [Field E] [Algebra S E]
    [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {u : Valuation B Γ}
    {q : Reduction v S} {r : Reduction u E}
    {D : Divisor K B} {d : Divisor S E}

structure Frame (q : Reduction v S) (r : Reduction u E)
    (D : Divisor K B) (d : Divisor S E) : Prop where
  base : Prolongation q r
  hB : IsFunctionField K B
  hE : IsFunctionField S E
  generic : 0 ≤ D
  special : 0 ≤ d
  positive : 0 < Divisor.degree D
  degree : Divisor.degree d = Divisor.degree D
  plain : Carries r D d ∅ ∅
  onto : Function.Surjective v
  root : RootClosed v
  spherical : Spherical v

namespace Frame
variable (H : Frame q r D d)
include H

theorem onto_base : Function.Surjective u := by
  intro a
  obtain ⟨x,rfl⟩ := H.onto a
  exact ⟨_,H.base.over x⟩

theorem root_base : RootClosed u := by
  intro b n hn
  obtain ⟨x,hx⟩ := H.onto (u b)
  obtain ⟨c,hc⟩ := H.root x n hn
  exact ⟨algebraMap K B c,by rw [H.base.over,hc,hx]⟩

variable {Y : Type*} [Field Y] [Algebra K Y] [Algebra B Y] [IsScalarTower K B Y]
    [FiniteDimensional B Y] [IsGalois B Y] [CharZero K]
open IntermediateField
variable {κ J : Type*} [Field κ] [Algebra κ E] [Fintype J]
    {p h : ℕ} [Fact p.Prime] [CharP S p] [ExpChar κ p] [PerfectRing κ p]
    {x : Eˣ} [Algebra.IsSeparable S⟮(x:E)⟯ E] {c : J → S}

theorem no_lift (hc : CoreFree p Gal(Y/B)) (hy : IsIntegrallyClosedIn K Y)
    (he : IsIntegrallyClosedIn S E) (hg : genus S E = 1)
    (hx : Transcendental S (x:E))
    (hs : ∀ b, powerDegree S p b = (p^b)^Fintype.card J)
    (hd : LabelBound κ (x:E) c p h (finrank B Y))
    (hn : h < Fintype.card J)
    (T : J → Place S E) (hi : Function.Injective T)
    (ho : ∀ i, 0 < (T i).ord (localCoord (x:E) c i))
    (hp : ∀ i, (T i).degree = 1)
    (hB : IsIntegrallyClosedIn K B) (hG : genus K B = 1)
    (t : J → Place K B) (hit : Function.Injective t) (hpt : ∀ i, (t i).degree = 1)
    (ha : ∀ Q : Place K Y, Place.restrict K B Q ∉ labels t → Place.ramificationIdx B Q = 1)
    (hb : Carries r D d (labels t) (labels T))
    (j : J) (hr : ∀ Q : Place K Y, Place.restrict K B Q = t j → p ∣ Place.ramificationIdx B Q)
    (hj : Carries r D d {t j} {T j})
    (hj' : Carries r D d (unmark (labels t) (t j)) (unmark (labels T) (T j)))
    {m : ℕ} {τ : Y ≃+* Y} {σ : B ≃+* B} {ρ : E ≃+* E} {δ : S ≃+* S}
    (hext : Extends τ σ) (hρ : Extends ρ δ)
    (hlift : Lifts r σ ρ) (hfin : IsOfFinOrder ρ)
    (hmn : m ∣ Fintype.card J)
    (hstable : ∀ V ∈ labels T, Place.equivOfRingEquiv δ ρ hρ V ∈ labels T)
    (hper : ∀ Q : Place S E, ∀ i : ℕ, FixesPlace (ρ^i) Q → m ∣ i * Q.degree)
    (hm : (2*finrank S⟮(x:E)⟯ E + h)*finrank B Y < m) : False := by
  classical
  obtain ⟨w,hw⟩ := Valued.extend u H.root_base Y
  let L := Reduction.Residue w
  let s := Reduction.canonical w
  obtain ⟨f,hf⟩ := reduce_map r s (algebraMap B Y) hw
  let _ : Algebra E L := f.toAlgebra
  let _ : Algebra S L := ((algebraMap E L).comp (algebraMap S E)).toAlgebra
  let _ : IsScalarTower S E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hs' : Prolongation r s := ⟨hw,fun x hx => (hf _ hx).symm⟩
  let I := ValOrbit B w
  let _ : Finite I := Set.finite_range _
  let _ := Fintype.ofFinite I
  let _ : Nonempty I := ⟨⟨_,1,rfl⟩⟩
  obtain ⟨P,hP⟩ := H.base.family hs'
  have hi' : Function.Injective (fun i : I => i.val) := Subtype.val_injective
  let _ : FiniteDimensional E L := hP.on_base.finite H.onto_base hi'
  have hL : IsFunctionField S L := H.hE.finite_extension
  let C := algebraicClosure S L
  let _ := hL.finiteDimensional_algebraicClosure
  have H' : Specialization P r C D d :=
    ⟨hP,H.hB,H.hB.finite_extension,H.hE,hL.algebraicClosure,hy,inferInstance,
      H.generic,H.special,H.positive,H.degree,H.plain,H.onto,H.spherical⟩
  exact H'.forbid (κ := κ) (c := c) hc hi' he hg hx hs hd hn T hi ho hp hB hG t hit hpt ha
    hb j hr hj hj' hext hρ hlift hfin hmn hstable hper hm

end Frame
end AWC.Curve
