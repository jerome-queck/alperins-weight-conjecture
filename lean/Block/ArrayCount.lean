module

public import Block.Chart

/-! # An upper bound independent of the distribution of the marks -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
open AWC.Sheets AWC.Sheets.Side AWC.Sheets.Double
universe u
variable {G R : Type u} [Group G] [Finite G] [CommRing R] {p r : ℕ}

def indicator (p : ℕ) (G R : Type u) [Group G] [Finite G] [CommRing R] : R[G] :=
  fromCoeffs fun x => if p ∣ orderOf x then 1 else 0

theorem indicator_central : Central (indicator p G R) := by
  apply central_of_coeff
  intro x y h
  obtain ⟨c,rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  have he : orderOf (c*x*c⁻¹) = orderOf x :=
    orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective x
  rw [indicator,coeff_fromCoeffs,coeff_fromCoeffs,he]

theorem indicator_supported : Supported p (indicator p G R) := by
  intro x hx
  rw [indicator,coeff_fromCoeffs,ite_eq_right hx]

theorem indicator_value {a : Prop} {x : G} (h : accept p a x) :
    value (indicator p G R) a x = 1 := by
  by_cases ha : a
  · rw [accept,ite_eq_left ha] at h
    rw [value,ite_eq_left ha,indicator,coeff_fromCoeffs,ite_eq_left h]
  rw [value,ite_eq_right ha]

theorem indicator_weight {d : Profile} (x : Label p d G) :
    weight (indicator p G R) d x.val = 1 := by
  cases d with
  | split a b =>
    rw [weight,indicator_value x.property.2.1,indicator_value x.property.2.2,one_mul]
  | ramified m => exact indicator_value x.property.2

def count (p n : ℕ) (G : Type u) [Group G] [Finite G] : ℕ :=
  (moment n (indicator p G (ULift.{u} ℤ))).down.toNat

theorem array_size {n : ℕ} (d : Fin r → Profile) (h : ∑ i, (d i).turns = 4)
    (hn : ∑ i, (d i).marks = n) :
    Nat.card (ArrayOf p d G) = Nat.card G * count p n G := by
  let _ := Fintype.ofFinite G
  have hh := point_tally (p := p) (indicator p G (ULift.{u} ℤ)) d
  rw [four_turns indicator_central indicator_supported d h hn,reduces_to_moment,
    tally_sum] at hh
  simp only [score,indicator_weight,Finset.prod_const_one,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one,← Nat.card_eq_fintype_card] at hh
  have he := congrArg (fun x : ULift.{u} ℤ => x.down.toNat) hh.symm
  rw [ULift.down_natCast,Int.toNat_natCast,show ∀ x y : ULift.{u} ℤ, (x*y).down = x.down*y.down from fun _ _ => rfl,
    ULift.down_natCast] at he
  rw [he,count]
  let y := (moment n (indicator p G (ULift.{u} ℤ))).down
  change ((Nat.card G : ℤ) * y).toNat = Nat.card G * y.toNat
  rcases le_total 0 y with hy|hy
  · rw [Int.toNat_mul (Int.natCast_nonneg _) hy,Int.toNat_natCast]
  rw [Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hy),
    Int.toNat_of_nonpos hy,mul_zero]

end AWC.Block.Marked
