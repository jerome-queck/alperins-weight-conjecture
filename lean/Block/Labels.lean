module

public import Block.Criterion
public import AWC.SheetBounds

/-! # Labels with inertia order divisible by the characteristic -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
open AWC.Sheets AWC.Sheets.Side AWC.Sheets.Double
universe u
variable {G J : Type*} [Group G] [Group J] {p n r : ℕ}

def accept (p : ℕ) (m : Prop) (a : G) : Prop := if m then p ∣ orderOf a else a = 1

theorem accept_map {m : Prop} {f : G →* J} (hf : Injective f) (a : G) :
    accept p m (f a) ↔ accept p m a := by
  simp only [accept,orderOf_injective f hf,(map_eq_one_iff _ hf)]

theorem accept_conj {m : Prop} (c a : G) : accept p m (c*a*c⁻¹) ↔ accept p m a :=
  accept_map (f:=(MulAut.conj c).toMonoidHom) (MulAut.conj c).injective a

def allows (p : ℕ) (d : Profile) (x : Double G) : Prop :=
  x.s = d.side ∧ match d with
  | .split a b => accept p a x.l ∧ accept p b x.r
  | .ramified m => accept p m (x.l * x.r)

abbrev Label (p : ℕ) (d : Profile) (G : Type*) [Group G] := {x : Double G // allows p d x}
abbrev Letter (p : ℕ) (m : Prop) (G : Type*) [Group G] := {a : G // accept p m a}

def splitLabel (p : ℕ) (a b : Prop) :
    Letter p a G × Letter p b G ≃ Label p (.split a b) G where
  toFun x := ⟨⟨x.1,x.2,plain⟩,rfl,x.1.property,x.2.property⟩
  invFun y := (⟨y.val.l,y.property.2.1⟩,⟨y.val.r,y.property.2.2⟩)
  left_inv _ := rfl
  right_inv y := Subtype.ext (same rfl rfl y.property.1.symm)

def turnLabel (p : ℕ) (m : Prop) :
    Letter p m G × G ≃ Label p (.ramified m) G where
  toFun x := ⟨⟨x.1.val*x.2,x.2⁻¹,cross⟩,rfl,by
    change accept p m (x.1.val*x.2*x.2⁻¹)
    rw [mul_inv_cancel_right]
    exact x.1.property⟩
  invFun y := (⟨y.val.l*y.val.r,y.property.2⟩,y.val.r⁻¹)
  left_inv x := Prod.ext (Subtype.ext (mul_inv_cancel_right _ _)) (inv_inv _)
  right_inv y := Subtype.ext (same (mul_inv_cancel_right _ _) (inv_inv _) y.property.1.symm)

end AWC.Block.Marked
