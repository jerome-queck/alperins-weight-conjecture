module

public import Block.ArrayCount

/-! # Reading inertia on each sheet -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function AWC.Sheets.Two
open scoped MonoidAlgebra Classical
open AWC.Sheets AWC.Sheets.Side AWC.Sheets.Double
universe u
variable {G R : Type u} [Group G] [CommRing R] {J H : Type*} [Group J] [Group H] {p : ℕ}
variable {ι : H →* J} {χ : J →* Side} {t : J} {w : R[G]}
variable (s : Two ι χ t)
include s

theorem induced_split (φ : H →* G) (c : G) {g : J} {a b : Prop}
    {x y : H} (hx : ι x = g) (hy : ι y = t*g*t⁻¹) :
    allows p (.split a b) (s.induce φ c g) ↔
      accept p a (φ x) ∧ accept p b (φ y) := by
  have hc : χ g = plain := (s.even g).mpr ⟨x,hx⟩
  have hl : (s.induce φ c g).l = φ x := by rw [← hx,s.induce_subgroup]
  have he : s.step g cross = y := by
    apply s.injective
    rw [s.step_eq,hc,mul_plain,rep_cross,hy]
  have hr : (s.induce φ c g).r = c⁻¹ * φ y * c := by
    change s.label φ c g cross = _
    rw [Two.label,he,hc,mul_plain,rep_cross]
  have hg : accept p b (c⁻¹*φ y*c) ↔ accept p b (φ y) := by
    simpa using (accept_conj (p:=p) (m:=b) c⁻¹ (φ y))
  simp only [allows,Profile.side,s.induce_side,hc,hl,hr,hg,true_and]

theorem induced_ramified (φ : H →* G) (c : G) {g : J} {a : Prop} {x : H}
    (hg : χ g = cross) (hx : ι x = g^2) :
    allows p (.ramified a) (s.induce φ c g) ↔ accept p a (φ x) := by
  have he := s.induce_subgroup φ c x
  rw [hx,pow_two,map_mul,mul_l,s.induce_side,hg,coord_cross] at he
  simp only [allows,Profile.side,s.induce_side,hg,he,true_and]

theorem weight_split (hw : Central w) (φ : H →* G) (c : G) {g : J} {a b : Prop}
    {x y : H} (hx : ι x = g) (hy : ι y = t*g*t⁻¹) :
    weight w (.split a b) (s.induce φ c g) = value w a (φ x) * value w b (φ y) := by
  have hc : χ g = plain := (s.even g).mpr ⟨x,hx⟩
  have hl : (s.induce φ c g).l = φ x := by rw [← hx,s.induce_subgroup]
  have he : s.step g cross = y := by
    apply s.injective
    rw [s.step_eq,hc,mul_plain,rep_cross,hy]
  have hr : (s.induce φ c g).r = c⁻¹ * φ y * c := by
    change s.label φ c g cross = _
    rw [Two.label,he,hc,mul_plain,rep_cross]
  rw [weight,hl,hr]
  simpa using congrArg (fun r => value w a (φ x) * r) (value_conj hw b c⁻¹ (φ y))

theorem weight_ramified (φ : H →* G) (c : G) {g : J} {a : Prop} {x : H}
    (hg : χ g = cross) (hx : ι x = g^2) :
    weight w (.ramified a) (s.induce φ c g) = value w a (φ x) := by
  have he := s.induce_subgroup φ c x
  rw [hx,pow_two,map_mul,mul_l,s.induce_side,hg,coord_cross] at he
  rw [weight,he]

end AWC.Block.Marked
