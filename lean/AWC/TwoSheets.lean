module

public import AWC.Double
public import Mathlib.Tactic.Group

/-! # Inducing a homomorphism from an index-two subgroup -/

@[expose] public section
noncomputable section
namespace AWC.Sheets
open Function
variable {G J : Type*} [Group G] [Group J] {p n r : ℕ}
open Side Double
variable {H : Type*} [Group H] {ι : H →* J} {χ : J →* Side} {t : J}

structure Two (ι : H →* J) (χ : J →* Side) (t : J) : Prop where
  injective : Injective ι
  even : ∀ g, χ g = plain ↔ ∃ h, ι h = g
  odd : χ t = cross

def rep (t : J) : Side → J
  | plain => 1
  | cross => t

@[simp] theorem rep_plain (t : J) : rep t plain = 1 := rfl
@[simp] theorem rep_cross (t : J) : rep t cross = t := rfl

namespace Two
variable (s : Two ι χ t)
include s

theorem on_subgroup (h : H) : χ (ι h) = plain := (s.even _).mpr ⟨h,rfl⟩

theorem on_rep (i : Side) : χ (rep t i) = i := by
  cases i
  · exact map_one _
  exact s.odd

theorem section_exists (g : J) (i : Side) :
    ∃ h, ι h = rep t i * g * (rep t (i * χ g))⁻¹ := by
  apply (s.even _).mp
  rw [map_mul,map_mul,map_inv,s.on_rep,s.on_rep,mul_inv_cancel]
  rfl

def step (g : J) (i : Side) : H := (s.section_exists g i).choose

theorem step_eq (g : J) (i : Side) :
    ι (s.step g i) = rep t i * g * (rep t (i * χ g))⁻¹ := (s.section_exists g i).choose_spec

theorem step_mul (g k : J) (i : Side) :
    s.step (g*k) i = s.step g i * s.step k (i * χ g) := by
  apply s.injective
  rw [map_mul,s.step_eq,s.step_eq,s.step_eq,map_mul,mul_assoc i]
  group

theorem step_one (i : Side) : s.step 1 i = 1 := by
  apply s.injective
  simp [s.step_eq]

theorem step_plain (h : H) : s.step (ι h) plain = h := by
  apply s.injective
  simp [s.step_eq,s.on_subgroup]

theorem step_odd : s.step t plain = 1 := by
  apply s.injective
  simp [s.step_eq,s.odd]

def label (φ : H →* G) (c : G) (g : J) (i : Side) :=
  (rep c i)⁻¹ * φ (s.step g i) * rep c (i * χ g)

theorem label_mul (φ : H →* G) (c : G) (g k : J) (i : Side) :
    s.label φ c (g*k) i = s.label φ c g i * s.label φ c k (i * χ g) := by
  rw [label,label,label,s.step_mul,map_mul,map_mul,mul_assoc i]
  group

def induce (φ : H →* G) (c : G) : J →* Double G where
  toFun g := ⟨s.label φ c g plain,s.label φ c g cross,χ g⟩
  map_one' := by simp [label,s.step_one];rfl
  map_mul' g k := by
    apply same
    · rw [mul_l]
      have h (i : Side) : (Double.mk (s.label φ c k plain) (s.label φ c k cross) (χ k)).coord i =
          s.label φ c k i := by cases i <;> rfl
      rw [h]
      exact s.label_mul φ c g k plain
    · rw [mul_r]
      have h (i : Side) : (Double.mk (s.label φ c k plain) (s.label φ c k cross) (χ k)).coord i =
          s.label φ c k i := by cases i <;> rfl
      rw [h]
      exact s.label_mul φ c g k cross
    exact map_mul χ g k

theorem induce_side (φ : H →* G) (c : G) (g : J) : (s.induce φ c g).s = χ g := rfl

theorem induce_coord (φ : H →* G) (c : G) (g : J) (i : Side) :
    (s.induce φ c g).coord i = s.label φ c g i := by cases i <;> rfl

theorem induce_subgroup (φ : H →* G) (c : G) (h : H) :
    (s.induce φ c (ι h)).l = φ h := by
  change s.label φ c (ι h) plain = _
  simp [label,s.step_plain,s.on_subgroup]

theorem induce_odd (φ : H →* G) (c : G) : (s.induce φ c t).l = c := by
  change s.label φ c t plain = _
  simp [label,s.step_odd,s.odd]

end Two
end AWC.Sheets
