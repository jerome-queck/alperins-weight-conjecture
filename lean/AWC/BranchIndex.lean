-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.MarkedMap
public import AWC.IndexDivisor
public import AWC.ConstantTower

/-!
# Excluding a Galois cover when the index is large

The hypotheses concern the two base curves, ramification in characteristic
zero, and a divisibility of Euler characteristics. All residue extensions,
their degrees and possible inseparability are handled in the proof.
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

open Filter
variable [IsGalois B Y] [Fintype I] [Nonempty I]
    {P : Places v w S (fun _ => L)} {r : Reduction u E}
    {D : Divisor K B} {d : Divisor S E}
    {A : Finset (Place K B)} {a : Finset (Place S E)}

namespace Specialization
variable (H : Specialization P r C D d)

end Specialization

theorem marked_elliptic {J : Type*} [Fintype J] {T : J → Place S E}
    (hg : genus S E = 1) (hi : Function.Injective T) (hp : ∀ i, (T i).degree = 1) :
    markedNu S (labels T) = Fintype.card J := by
  rw [markedNu,reducedDegree_self,labels_degree hi hp,nu,hg]
  norm_num

namespace Specialization
variable (H : Specialization P r C D d)
open IntermediateField
variable {κ J : Type*} [Field κ] [Algebra κ E] [Fintype J]
    {p h : ℕ} [Fact p.Prime] [CharP S p] [ExpChar κ p] [PerfectRing κ p]
    {x : Eˣ} [Algebra.IsSeparable S⟮(x:E)⟯ E] {c : J → S}
include H

theorem exclude [CharZero K] (hc : CoreFree p Gal(Y/B)) (hw : Function.Injective w)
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
    {m : ℤ} (hm : m ∣ nu K K Y - (Fintype.card I : ℤ)*nu S C L)
    (hm' : 2*(2*(finrank S⟮(x:E)⟯ E : ℤ) + h)*finrank B Y < m) : False := by
  have hu := H.lower (κ := κ) (c := c) hw he hg.ge hx hs hd hn T hi ho hp
  have hd' := H.degree_eq hw
  have ht := marked_charZero H.hB H.hY hB H.hy (labels t) ha
  rw [marked_elliptic hG hit hpt,mul_comm] at ht
  obtain ⟨heq,hsub⟩ := H.no_gap hd' hb ht hu hm hm'
  let _ := charP_of_injective_algebraMap (algebraMap S L).injective p
  exact H.not_galois hd' heq he hb (by rw [marked_elliptic hg hi hp,mul_comm]; exact ht)
    (mem_labels.mpr ⟨j,rfl⟩) (mem_labels.mpr ⟨j,rfl⟩) (hpt j) (hp j) hj hj' hr (H.galois hw hc)

end Specialization

end

/-! ## Lifting periods through a finite extension and restricting to the exact constants -/

section
open Module TauCeti TauCeti.AlgebraicGeometry Function
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
    {τ : L ≃+* L} {σ : C ≃+* C}

theorem Extends.finite [FiniteDimensional C L] (h : Extends τ σ)
    (hf : IsOfFinOrder σ) : IsOfFinOrder τ := by
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  have he' := h.pow n
  rw [he] at he'
  let g : Gal(L/C) := AlgEquiv.ofCommutes (τ^n) he'
  let f : Gal(L/C) →* (L ≃+* L) :=
    { toFun := AlgEquiv.toRingEquiv
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hg : f g ^ orderOf g = 1 := by rw [← map_pow,pow_orderOf_eq_one,map_one]
  exact (show IsOfFinOrder (τ^n) from isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_,orderOf_pos g,hg⟩).of_pow hn.ne'

variable {S : Type*} [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
    [FiniteDimensional S C] {δ : S ≃+* S}

theorem constant_image (h : Extends τ δ) (hL : IsFunctionField C L)
    (hl : IsIntegrallyClosedIn C L) (c : C) :
    ∃ d : C, algebraMap C L d = τ (algebraMap C L c) := by
  apply ((hL.of_finiteDimensional (k := S)).isAlgebraic_iff_mem_range_algebraMap hL hl).mp
  have ha := (Algebra.IsIntegral.isIntegral (R := S) c).map (IsScalarTower.toAlgHom S C L)
  exact (ha.map_of_comp_eq δ.toRingHom τ.toRingHom (RingHom.ext fun z => (h z).symm)).isAlgebraic

theorem constant_motion (h : Extends τ δ) (hL : IsFunctionField C L)
    (hl : IsIntegrallyClosedIn C L) : ∃ σ : C ≃+* C, Extends τ σ := by
  apply restrict_motion
  intro x
  constructor
  · rintro ⟨c,rfl⟩
    exact constant_image h hL hl c
  rintro ⟨c,hc⟩
  obtain ⟨a,ha⟩ := constant_image h.symm hL hl c
  exact ⟨a, by rwa [hc,τ.symm_apply_apply] at ha⟩

variable {E : Type*} [Field E] [Algebra S E] [Algebra E L] [IsScalarTower S E L]
    [FiniteDimensional E L] {ρ : E ≃+* E}

omit [FiniteDimensional S C] in
theorem FixesPlace.restrict {P : Place C L} (h : FixesPlace τ P) (he : Extends τ ρ) :
    FixesPlace ρ (Place.restrict S E P) := by
  intro x
  apply (pow_left_inj₀ zero_le zero_le (Place.ramificationIdx_pos E P).ne').mp
  rw [← Place.valuation_algebraMap_restrict,← Place.valuation_algebraMap_restrict,← he,h]

theorem residual_index (h : Extends τ ρ) (hs : Extends ρ δ) (hf : IsOfFinOrder ρ)
    (hL : IsFunctionField C L) (hl : IsIntegrallyClosedIn C L) {m : ℕ}
    (hi : ∀ P : Place S E, ∀ i : ℕ, FixesPlace (ρ^i) P → m ∣ i * P.degree) :
    (m:ℤ) ∣ nu S C L := by
  obtain ⟨a,ha⟩ := constant_motion (h.trans hs) hL hl
  apply genus_index ha (h.finite hf) hL hl (k := finrank S C)
  intro P i hp
  rw [Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict S E P,
    mul_left_comm]
  exact dvd_mul_of_dvd_right (hi _ i (hp.restrict (h.pow i))) _

end

/-! ## Degrees on the generic fibre from periods of the branch points -/

open Module TauCeti TauCeti.AlgebraicGeometry Function
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
    {τ : L ≃+* L} {σ : C ≃+* C}

variable {E : Type*} [Field E] [Algebra C E] [Algebra E L] [IsScalarTower C E L]
    [FiniteDimensional E L] {ρ : E ≃+* E} {m : ℕ}

theorem restrict_move (h : Extends τ ρ) (hs : Extends ρ σ) (P : Place C L) :
    Place.restrict C E (Place.equivOfRingEquiv σ τ (h.trans hs) P) =
      Place.equivOfRingEquiv σ ρ hs (Place.restrict C E P) := by
  apply (Place.restrict_eq_iff_integers_le _ _ _ _).mpr
  intro x hx
  rw [Place.mem_integers_iff,Place.valuation_equivOfRingEquiv,h.symm,← Place.mem_integers_iff,
    ← Place.mem_integers_restrict_iff C E P]
  rwa [Place.mem_integers_iff,Place.valuation_equivOfRingEquiv,← Place.mem_integers_iff] at hx

def Cycles (hs : Extends ρ σ) (A : Finset (Place C E)) (m : ℕ) : Prop :=
  (∀ x ∈ A, Place.equivOfRingEquiv σ ρ hs x ∈ A) ∧
  ∀ x ∈ A, ∀ i : ℕ, FixesPlace (ρ^i) x → m ∣ i

omit [Algebra C L] [Algebra E L] [IsScalarTower C E L] [FiniteDimensional E L] in
theorem Cycles.degree {hs : Extends ρ σ} {A : Finset (Place C E)} (hc : Cycles hs A m) :
    (m:ℤ) ∣ reducedDegree C A := by
  rw [reducedDegree_self,WeilDivisor.ofFinset_eq_sum,map_sum]
  simp only [Divisor.degree_ofPoint]
  refine orbit_divides (Place.equivOfRingEquiv σ ρ hs).injective _
    (fun P => by rw [Place.degree_equivOfRingEquiv]) ?_ hc.1
  intro P hp j hj
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (hc.2 P hp j (fixes_of_period hs P j hj))) _

theorem Cycles.pull {hs : Extends ρ σ} {A : Finset (Place C E)}
    (hc : Cycles hs A m) (h : Extends τ ρ) : Cycles (h.trans hs) (fibre C L A) m := by
  constructor
  · intro P hp
    rw [mem_fibre,restrict_move h hs]
    exact hc.1 _ (mem_fibre.mp hp)
  · exact fun _ hp i hi => hc.2 _ (mem_fibre.mp hp) i (hi.restrict (h.pow i))

theorem generic_index [Algebra.IsSeparable E L] [CharZero C]
    (hL : IsFunctionField C L) (hl : IsIntegrallyClosedIn C L)
    (hE : IsFunctionField C E) (he : IsIntegrallyClosedIn C E) (hg : genus C E = 1)
    {hs : Extends ρ σ} {A : Finset (Place C E)}
    (hc : Cycles hs A m) (h : Extends τ ρ)
    (ha : ∀ Q : Place C L, Place.restrict C E Q ∉ A → Place.ramificationIdx E Q = 1) :
    (m:ℤ) ∣ nu C C L := by
  have ht := marked_charZero hE hL he hl A ha
  have hn : nu C C E = 0 := by rw [nu,hg]; norm_num
  rw [markedNu,markedNu,hn,zero_add] at ht
  rw [eq_sub_of_add_eq ht]
  exact dvd_sub (dvd_mul_of_dvd_right hc.degree _) (hc.pull h).degree

end AWC.Curve
