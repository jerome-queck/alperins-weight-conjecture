module

public import AWC.LexIsometry
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Algebra

/-! # A unipotent shift on the independent parameters in characteristic p -/

@[expose] public section
noncomputable section
namespace AWC.LexField
open Function MonomialOrder MvPolynomial
variable {κ : Type*} [Field κ] {n p s : ℕ}


def param (n i : ℕ) : MvPolynomial (Fin n) κ :=
  if h : i < n then X ⟨i,h⟩ else 0

def delta (n : ℕ) (κ : Type*) [Field κ] :
    MvPolynomial (Fin n) κ →ₐ[κ] MvPolynomial (Fin n) κ :=
  aeval fun i => X i + param n (i.val+1)

theorem delta_param (n i : ℕ) : delta n κ (param n i) = param n i + param n (i+1) := by
  by_cases hi : i < n
  · rw [param,dite_eq_left hi,delta,aeval_X]
  simp [param,hi,show ¬ i + 1 < n by omega]

theorem delta_val (f : MvPolynomial (Fin n) κ) :
    val (Fin n) κ (delta n κ f) = val (Fin n) κ f := by
  apply val_variables
  intro i
  rw [delta,aeval_X,param]
  split
  · apply Valuation.map_add_eq_of_lt_left
    exact val_X_lt (show i.val < i.val + 1 from Nat.lt_succ_self _)
  rw [add_zero]

theorem delta_inj : Injective (delta n κ) := by
  intro f g e
  by_contra hn
  have h := delta_val (f-g)
  rw [map_sub,e,sub_self,map_zero] at h
  exact val_ne (sub_ne_zero.mpr hn) h.symm

theorem diff_param (i k : ℕ) :
    (((delta n κ).toLinearMap - 1) ^ k : Module.End κ _) (param n i) = param n (i+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,LinearMap.sub_apply,one_apply_eq_self,
      AlgHom.toLinearMap_apply,delta_param,add_sub_cancel_left]
    rfl

theorem delta_pow [Fact p.Prime] [CharP κ p] (hn : n = p^s) :
    delta n κ ^ n = 1 := by
  let _ := charP_of_injective_algebraMap
    (algebraMap κ (Module.End κ (MvPolynomial (Fin n) κ))).injective p
  let d := (delta n κ).toLinearMap
  have he : ((d - 1) ^ n : Module.End κ _) = d ^ n - 1 := by
    conv_lhs => arg 2;rw [hn]
    rw [sub_pow_expChar_pow_of_commute p s (Commute.one_right d),one_pow,← hn]
  apply algHom_ext
  intro i
  have hz := diff_param (n := n) (κ := κ) i.val n
  rw [show (delta n κ).toLinearMap = d from rfl,he,LinearMap.sub_apply,one_apply_eq_self,
    param,dite_eq_left i.isLt,param,dite_eq_right (by omega),sub_eq_zero,pow_apply_eq_iterate] at hz
  rw [AlgHom.coe_pow]
  exact hz

end AWC.LexField
