-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.LexValue
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.FieldTheory.Galois.Basic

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

/-! ## Cyclic isometry of the rational function field -/

abbrev R (n : ℕ) (κ : Type*) [Field κ] := MvPolynomial (Fin n) κ
abbrev F (n : ℕ) (κ : Type*) [Field κ] := Fr (Fin n) κ
abbrev incl (n : ℕ) (κ : Type*) [Field κ] := algebraMap (R n κ) (F n κ)

def change (n : ℕ) (κ : Type*) [Field κ] : F n κ →+* F n κ :=
  IsFractionRing.lift (g := (incl n κ).comp (delta n κ).toRingHom)
    ((IsFractionRing.injective _ _).comp delta_inj)

theorem change_incl (x : R n κ) :
    change n κ (incl n κ x) = incl n κ (delta n κ x) :=
  IsFractionRing.lift_algebraMap _ _

theorem change_constant (x : κ) :
    change n κ (algebraMap κ (F n κ) x) = algebraMap κ (F n κ) x := by
  rw [IsScalarTower.algebraMap_apply κ (R n κ) (F n κ),change_incl,AlgHom.commutes]

theorem change_isometry (x : F n κ) :
    v (Fin n) κ (change n κ x) = v (Fin n) κ x := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (R n κ) x
  rw [map_div₀,change_incl,change_incl,map_div₀,map_div₀,v_apply,v_apply,v_apply,v_apply,
    delta_val,delta_val]

theorem change_period [Fact p.Prime] [CharP κ p] (hn : n = p^s) (x : F n κ) :
    (change n κ)^[n] x = x := by
  have hd : Semiconj (incl n κ) (delta n κ) (change n κ) := fun x => (change_incl x).symm
  have he (x : R n κ) : (change n κ)^[n] (incl n κ x) = incl n κ x := by
    rw [← hd.iterate_right n x,← AlgHom.coe_pow,delta_pow hn];rfl
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (R n κ) x
  have hh (i : ℕ) (x y : F n κ) :
      (change n κ)^[i] (x/y) = (change n κ)^[i] x / (change n κ)^[i] y := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply',ih,map_div₀,iterate_succ_apply',iterate_succ_apply']
  rw [hh,he,he]

theorem motion (κ : Type*) [Field κ] [Fact p.Prime] [CharP κ p] (hn : n = p^s) :
    ∃ δ : Gal(F n κ/κ), δ^n = 1 ∧ ∀ x, δ x = change n κ x := by
  have hn' : 0 < n := hn ▸ pow_pos (Fact.out : p.Prime).pos s
  let f : F n κ →ₐ[κ] F n κ := { toRingHom := change n κ, commutes' := change_constant }
  have hs : Surjective f := by
    intro x
    refine ⟨(change n κ)^[n-1] x,?_⟩
    change change n κ _ = x
    rw [← iterate_succ_apply' (change n κ) (n-1) x,show (n-1).succ = n by omega,change_period hn]
  let δ := AlgEquiv.ofBijective f ⟨f.injective,hs⟩
  refine ⟨δ,AlgEquiv.ext fun x => ?_,fun _ => rfl⟩
  rw [AlgEquiv.coe_pow]
  exact change_period hn x

/-! ## One orbit generates the full rational parameter field -/

variable {L : Type*} [Field L] (g : F n κ →+* L) (B : Subfield L)

theorem generators (hc : ∀ a, g (algebraMap κ (F n κ) a) ∈ B)
    (hx : ∀ i, g (incl n κ (X i)) ∈ B) (x : F n κ) : g x ∈ B := by
  have h (f : R n κ) : g (incl n κ f) ∈ B := by
    induction f using MvPolynomial.induction_on with
    | C a =>
      have he := hc a
      rw [IsScalarTower.algebraMap_apply κ (R n κ) (F n κ)] at he
      exact he
    | add _ _ ha hb => rw [map_add,map_add];exact B.add_mem ha hb
    | mul_X _ i ha => rw [map_mul,map_mul];exact B.mul_mem ha (hx i)
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (R n κ) x
  rw [map_div₀]
  exact B.div_mem (h a) (h b)

def seed (n : ℕ) (a : κ) : F n κ :=
  algebraMap κ (F n κ) a + (incl n κ (param n 0))⁻¹

theorem seed_residue (hn : 0 < n) (a : κ) :
    v (Fin n) κ (seed n a - algebraMap κ (F n κ) a) < 1 := by
  rw [seed,add_sub_cancel_left,map_inv₀,v_apply,param,dite_eq_left hn]
  exact inv_lt_one_of_one_lt₀ (one_lt_val_X _)

theorem orbit_generates {δ : Gal(F n κ/κ)} (hd : δ^n = 1) (hd' : ∀ x, δ x = change n κ x)
    (hn : 0 < n) (a : κ) (hc : ∀ c, g (algebraMap κ (F n κ) c) ∈ B)
    (ho : ∀ i : Fin n, g ((δ^i.val) (seed n a)) ∈ B)
    (x : F n κ) : g x ∈ B := by
  have hm (m i : ℕ) : g ((δ^i) (incl n κ (param n m))) ∈ B := by
    induction m generalizing i with
    | zero =>
      have he : g ((δ^i) (seed n a)) ∈ B := by
        rw [pow_eq_pow_mod i hd]
        exact ho ⟨_,Nat.mod_lt _ hn⟩
      rw [seed,map_add,AlgEquiv.commutes,map_inv₀,map_add,map_inv₀] at he
      simpa only [add_sub_cancel_left,inv_inv] using B.inv_mem (B.sub_mem he (hc a))
    | succ m ih =>
      have h := B.sub_mem (ih (i+1)) (ih i)
      rw [pow_succ,AlgEquiv.mul_apply,hd',change_incl,delta_param,map_add,map_add,map_add,
        add_sub_cancel_left] at h
      exact h
  apply generators g B hc _ x
  intro i
  have he := hm i.val 0
  rw [pow_zero,AlgEquiv.one_apply,param,dite_eq_left i.isLt] at he
  exact he

end AWC.LexField
