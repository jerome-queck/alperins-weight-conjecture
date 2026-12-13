module

public import AWC.Double

/-! # Allowed labels at a point of a quadratic cover -/

@[expose] public section
noncomputable section
namespace AWC.Sheets
open Function
variable {G J : Type*} [Group G] [Group J] {p n r : ℕ}
open scoped Classical
open Side Double

def flag (m : Prop) : ℕ := if m then 1 else 0

def good (p : ℕ) (m : Prop) (a : G) : Prop := if m then PElem p a ∧ a ≠ 1 else a = 1

theorem good_iff_order {m : Prop} [hp : Fact p.Prime] (a : G) :
    good p m a ↔ (m → ∃ i : ℕ, orderOf a = p^(i+1)) ∧ (¬m → orderOf a = 1) := by
  by_cases h : m
  · simp only [good,h,ite_true,not_true_eq_false,IsEmpty.forall_iff,and_true,true_implies]
    constructor
    · rintro ⟨⟨n,hn⟩,ha⟩
      obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_iff_pow_eq_one.mpr hn)
      cases i with
      | zero => exact (ha (orderOf_eq_one_iff.mp (hi.trans (pow_zero _)))).elim
      | succ i => exact ⟨i,hi⟩
    rintro ⟨i,hi⟩
    refine ⟨⟨_,orderOf_dvd_iff_pow_eq_one.mp hi.dvd⟩,fun ha => ?_⟩
    rw [ha,orderOf_one] at hi
    exact (one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero i)).ne hi
  · simp [good,h,orderOf_eq_one_iff]

theorem good_map {m : Prop} {f : G →* J} (hf : Injective f) (a : G) :
    good p m (f a) ↔ good p m a := by
  have he : ∀ x, f x = 1 ↔ x = 1 := fun x =>
    ⟨fun h => hf (h.trans (map_one f).symm),by rintro rfl;exact map_one _⟩
  simp only [good,PElem,Ne,← map_pow,he]

theorem good_conj {m : Prop} (c a : G) : good p m (c*a*c⁻¹) ↔ good p m a :=
  good_map (f:=(MulAut.conj c).toMonoidHom) (MulAut.conj c).injective a

inductive Profile where
  | split (a b : Prop)
  | ramified (m : Prop)

namespace Profile

def side : Profile → Side
  | split _ _ => plain
  | ramified _ => cross

def left : Profile → ℕ
  | split a _ => flag a
  | ramified m => flag m

def right : Profile → ℕ
  | split _ b => flag b
  | ramified _ => 0

def marks (d : Profile) := d.left + d.right

def turns (d : Profile) := flag (d.side = cross)

def allows (p : ℕ) (d : Profile) (x : Double G) : Prop :=
  x.s = d.side ∧ match d with
  | split a b => good p a x.l ∧ good p b x.r
  | ramified m => good p m (x.l * x.r)

end Profile

abbrev Local (p : ℕ) (d : Profile) (G : Type*) [Group G] := {x : Double G // d.allows p x}
abbrev Allowed (p : ℕ) (m : Prop) (G : Type*) [Group G] := {a : G // good p m a}

def splitEquiv (p : ℕ) (a b : Prop) :
    Allowed p a G × Allowed p b G ≃ Local p (.split a b) G where
  toFun x := ⟨⟨x.1,x.2,plain⟩,rfl,x.1.property,x.2.property⟩
  invFun y := (⟨y.val.l,y.property.2.1⟩,⟨y.val.r,y.property.2.2⟩)
  left_inv _ := rfl
  right_inv y := Subtype.ext (same rfl rfl y.property.1.symm)

def turnEquiv (p : ℕ) (m : Prop) :
    Allowed p m G × G ≃ Local p (.ramified m) G where
  toFun x := ⟨⟨x.1.val*x.2,x.2⁻¹,cross⟩,rfl,by
    change good p m (x.1.val*x.2*x.2⁻¹)
    rw [mul_inv_cancel_right]
    exact x.1.property⟩
  invFun y := (⟨y.val.l*y.val.r,y.property.2⟩,y.val.r⁻¹)
  left_inv x := Prod.ext (Subtype.ext (mul_inv_cancel_right _ _)) (inv_inv _)
  right_inv y := Subtype.ext (same (mul_inv_cancel_right _ _) (inv_inv _) y.property.1.symm)

end AWC.Sheets
