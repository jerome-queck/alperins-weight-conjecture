module

public import AWC.FractionMotion

/-! # One orbit generates the full rational parameter field -/

@[expose] public section
noncomputable section
namespace AWC.LexField
open Function MonomialOrder MvPolynomial
variable {κ : Type*} [Field κ] {n p s : ℕ}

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
