module

public import AWC.TwoSheets
public import AWC.LocalLabels

/-! # Recovering the subgroup map and the second-sheet choice -/

@[expose] public section
noncomputable section
namespace AWC.Sheets
open Function
variable {G J : Type*} [Group G] [Group J] {p n r : ℕ}
open Side Double
variable {H : Type*} [Group H] {ι : H →* J} {χ : J →* Side} {t : J}

namespace Two
variable (s : Two ι χ t)
include s

theorem induce_inj {φ φ' : H →* G} {c c' : G} (e : s.induce φ c = s.induce φ' c') :
    φ = φ' ∧ c = c' := by
  constructor
  · apply MonoidHom.ext
    intro h
    rw [← s.induce_subgroup φ c,← s.induce_subgroup φ' c',e]
  rw [← s.induce_odd φ c,← s.induce_odd φ' c',e]

theorem induce_surj {ψ : J →* Double G} (hψ : ∀ g, (ψ g).s = χ g) :
    ∃ (φ : H →* G) (c : G), s.induce φ c = ψ := by
  let φ : H →* G :=
    { toFun := fun h => (ψ (ι h)).l
      map_one' := by simp
      map_mul' := fun h k => by rw [map_mul,map_mul,mul_l,hψ,s.on_subgroup,coord_plain] }
  let c := (ψ t).l
  have hrep (i : Side) : (ψ (rep t i)).l = rep c i := by
    cases i
    · simp
    rfl
  have hcoord (g : J) (i : Side) : (s.induce φ c g).coord i = (ψ g).coord i := by
    have he : ι (s.step g i) * rep t (i * χ g) = rep t i * g := by
      rw [s.step_eq,inv_mul_cancel_right]
    have h := congrArg (fun x => (ψ x).l) he
    rw [map_mul,mul_l,hψ,s.on_subgroup,coord_plain,hrep,map_mul,mul_l,hψ,
      s.on_rep,hrep] at h
    rw [s.induce_coord,label,mul_assoc]
    exact inv_mul_eq_iff_eq_mul.mpr h
  refine ⟨φ,c,MonoidHom.ext fun g => ?_⟩
  exact same (hcoord g plain) (hcoord g cross) (hψ g).symm

theorem allows_split (φ : H →* G) (c : G) {g : J} {a b : Prop}
    {x y : H} (hx : ι x = g) (hy : ι y = t*g*t⁻¹) :
    Profile.allows p (.split a b) (s.induce φ c g) ↔
      good p a (φ x) ∧ good p b (φ y) := by
  have hc : χ g = plain := (s.even g).mpr ⟨x,hx⟩
  have hl : (s.induce φ c g).l = φ x := by rw [← hx,s.induce_subgroup]
  have he : s.step g cross = y := by
    apply s.injective
    rw [s.step_eq,hc,mul_plain,rep_cross,hy]
  have hr : (s.induce φ c g).r = c⁻¹ * φ y * c := by
    change s.label φ c g cross = _
    rw [label,he,hc,mul_plain,rep_cross]
  have hg : good p b (c⁻¹*φ y*c) ↔ good p b (φ y) := by
    simpa using (good_conj (p:=p) (m:=b) c⁻¹ (φ y))
  simp only [Profile.allows,Profile.side,s.induce_side,hc,hl,hr,hg,true_and]

theorem allows_ramified (φ : H →* G) (c : G) {g : J} {a : Prop} {x : H}
    (hg : χ g = cross) (hx : ι x = g^2) :
    Profile.allows p (.ramified a) (s.induce φ c g) ↔ good p a (φ x) := by
  have he := s.induce_subgroup φ c x
  rw [hx,pow_two,map_mul,mul_l,s.induce_side,hg,coord_cross] at he
  simp only [Profile.allows,Profile.side,s.induce_side,hg,he,true_and]

end Two
end AWC.Sheets
