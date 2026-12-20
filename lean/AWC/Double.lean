-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Moment
public import Mathlib.Tactic.Group

/-! # The two-sheet wreath product -/

@[expose] public section
noncomputable section
namespace AWC.Sheets
open Function
variable {G J : Type*} [Group G] [Group J] {p n r : ℕ}

section
inductive Side where
  | plain
  | cross
  deriving DecidableEq

open Side

instance : Fintype Side := ⟨{plain,cross},by intro x; cases x <;> simp⟩

def Side.times : Side → Side → Side
  | plain, s => s
  | cross, plain => cross
  | cross, cross => plain

instance : CommGroup Side where
  mul := Side.times
  one := plain
  inv := id
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul _ := rfl
  mul_one s := by cases s <;> rfl
  mul_comm s t := by cases s <;> cases t <;> rfl
  inv_mul_cancel s := by cases s <;> rfl

@[simp] theorem one_side : (1 : Side) = plain := rfl
@[simp] theorem plain_mul (s : Side) : plain * s = s := rfl
@[simp] theorem mul_plain (s : Side) : s * plain = s := mul_one _
@[simp] theorem cross_mul_cross : cross * cross = plain := rfl
@[simp] theorem side_inv (s : Side) : s⁻¹ = s := rfl
@[simp] theorem side_mul_self (s : Side) : s*s = plain := by cases s <;> rfl

@[ext] structure Double (G : Type*) where
  l : G
  r : G
  s : Side

instance [Fintype G] : Fintype (Double G) :=
  Fintype.ofEquiv (G × G × Side)
    ⟨fun x => ⟨x.1,x.2.1,x.2.2⟩,fun y => (y.l,y.r,y.s),fun _ => rfl,fun _ => rfl⟩

namespace Double

omit [Group G] in
theorem same {x y : Double G} (hl : x.l = y.l) (hr : x.r = y.r) (hs : x.s = y.s) : x = y := by
  cases x; cases y; simp_all

def coord (x : Double G) : Side → G
  | plain => x.l
  | cross => x.r

omit [Group G] in
@[simp] theorem coord_plain (x : Double G) : x.coord plain = x.l := rfl
omit [Group G] in
@[simp] theorem coord_cross (x : Double G) : x.coord cross = x.r := rfl

def combine (x y : Double G) : Double G :=
  ⟨x.l * y.coord x.s, x.r * y.coord (cross*x.s), x.s * y.s⟩

def reverse (x : Double G) : Double G :=
  ⟨(x.coord x.s)⁻¹,(x.coord (cross*x.s))⁻¹,x.s⟩

instance : Group (Double G) where
  mul := combine
  one := ⟨1,1,plain⟩
  inv := reverse
  mul_assoc := by
    intro x y z
    change combine (combine x y) z = combine x (combine y z)
    obtain ⟨a,b,s⟩ := x
    obtain ⟨c,d,t⟩ := y
    obtain ⟨e,f,u⟩ := z
    cases s <;> cases t <;> cases u <;> simp [combine, mul_assoc]
  one_mul x := by
    change combine ⟨1,1,plain⟩ x = x
    cases x; simp [combine]
  mul_one x := by
    change combine x ⟨1,1,plain⟩ = x
    obtain ⟨a,b,s⟩ := x
    cases s <;> simp [combine]
  inv_mul_cancel x := by
    change combine (reverse x) x = ⟨1,1,plain⟩
    obtain ⟨a,b,s⟩ := x
    cases s <;> simp [combine,reverse]

@[simp] theorem one_l : (1 : Double G).l = 1 := rfl
@[simp] theorem one_r : (1 : Double G).r = 1 := rfl
@[simp] theorem one_s : (1 : Double G).s = plain := rfl
@[simp] theorem mul_s (x y : Double G) : (x*y).s = x.s * y.s := rfl
theorem mul_l (x y : Double G) : (x*y).l = x.l * y.coord x.s := rfl
theorem mul_r (x y : Double G) : (x*y).r = x.r * y.coord (cross*x.s) := rfl
theorem eq_one (x : Double G) :
    x = 1 ↔ x.l = 1 ∧ x.r = 1 ∧ x.s = plain := by
  exact ⟨by rintro rfl;exact ⟨rfl,rfl,rfl⟩,fun h => same h.1 h.2.1 h.2.2⟩

def sign : Double G →* Side := ⟨⟨Double.s,rfl⟩,fun _ _ => rfl⟩

def first : G →* Double G where
  toFun a := ⟨a,1,plain⟩
  map_one' := rfl
  map_mul' _ _ := same rfl (one_mul _).symm rfl

def second : G →* Double G where
  toFun a := ⟨1,a,plain⟩
  map_one' := rfl
  map_mul' _ _ := same (one_mul _).symm rfl rfl

def flip (a : G) : Double G := ⟨a,a⁻¹,cross⟩

theorem first_second (a b : G) : first a * second b = ⟨a,b,plain⟩ :=
  same (mul_one _) (one_mul _) rfl

theorem second_first (a b : G) : second a * first b = ⟨b,a,plain⟩ :=
  same (one_mul _) (mul_one _) rfl

end Double

end

/-! ## Inducing a homomorphism from an index-two subgroup -/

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
