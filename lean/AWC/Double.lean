module

public import AWC.Generate

/-! # The two-sheet wreath product -/

@[expose] public section
noncomputable section
namespace AWC.Sheets
open Function
variable {G J : Type*} [Group G] [Group J] {p n r : ℕ}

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
theorem coord_mul (x y : Double G) (i : Side) :
    (x*y).coord i = x.coord i * y.coord (i*x.s) := by cases i <;> rfl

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
end AWC.Sheets
