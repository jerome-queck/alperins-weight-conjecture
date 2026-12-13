module

public import AWC.Unipotent
public import Mathlib.FieldTheory.Galois.Basic

/-! # Cyclic isometry of the rational function field -/

@[expose] public section
noncomputable section
namespace AWC.LexField
open Function MonomialOrder MvPolynomial
variable {κ : Type*} [Field κ] {n p s : ℕ}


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
  let f : F n κ →ₐ[κ] F n κ := ⟨change n κ,change_constant⟩
  have hs : Surjective f := by
    intro x
    refine ⟨(change n κ)^[n-1] x,?_⟩
    change change n κ _ = x
    rw [← iterate_succ_apply' (change n κ) (n-1) x,show (n-1).succ = n by omega,change_period hn]
  let δ := AlgEquiv.ofBijective f ⟨f.injective,hs⟩
  refine ⟨δ,AlgEquiv.ext fun x => ?_,fun _ => rfl⟩
  rw [AlgEquiv.coe_pow]
  exact change_period hn x

end AWC.LexField
