module

public import AWC.Simultaneous

/-! # The sum of degrees of the residue fields is bounded by the extension degree -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Function
variable {K Γ E I : Type*} [Field K] [Field E] [Algebra K E]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {w : I → Valuation E Γ}

variable {k L : Type*} [Field k] [Field L] [Algebra k L]
namespace Places
variable (P : Places v w k (fun _ => L))


theorem lift_independent {J : Type*} {f : J → I → L} (h : LinearIndependent k f)
    (x : J → E) (hx : ∀ j, Bounded w (x j)) (hf : ∀ j i, (P.res i).red (x j) = f j i) :
    LinearIndependent K x := by
  apply linearIndependent_iff'.mpr
  intro t a ha j hj
  by_contra hn
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image t (fun r => v (a r)) ⟨j,hj⟩
  have hp : 0 < v (a m) := (pos_of_ne_zero (mt (v.zero_iff.mp) hn)).trans_le (hmax j hj)
  let b := fun i => (a m)⁻¹ * a i
  have hb (l) (hl : l ∈ t) : v (b l) ≤ 1 := by
    rw [show b l = (a m)⁻¹ * a l from rfl,map_mul,map_inv₀,inv_mul_le_one₀ hp]; exact hmax l hl
  have hz : (∑ l ∈ t, b l • x l) = 0 := by
    simp only [b,mul_smul,← Finset.smul_sum,ha,smul_zero]
  have he : (∑ l ∈ t, P.base.red (b l) • f l) = 0 := by
    funext i
    rw [Finset.sum_apply,Pi.zero_apply]
    have hred := congrArg (P.res i).red hz
    rw [(P.res i).sum (fun l hl => by
      rw [P.over.smul]
      exact (mul_le_of_le_one_right zero_le (hx l i)).trans (hb _ hl)),
      Reduction.at_zero] at hred
    refine Eq.trans (Finset.sum_congr rfl ?_) hred
    intro l hl
    rw [Pi.smul_apply,Algebra.smul_def,Algebra.smul_def,
      (P.res i).mul (by rw [P.over i]; exact hb _ hl) (hx l _),P.compat _ (hb _ hl),hf]
  have hem := linearIndependent_iff'.mp h t (fun j => P.base.red (b j)) he m hm
  have hm₀ : a m ≠ 0 := fun ha => hp.ne' (by rw [ha,map_zero])
  rw [show b m = 1 from inv_mul_cancel₀ hm₀,P.base.one] at hem
  exact one_ne_zero hem

variable [Fintype I] [FiniteDimensional K E]

include P in
theorem upper (ho : Surjective v) (hd : Injective w) :
    finrank k (I → L) ≤ finrank K E ∧ FiniteDimensional k (I → L) := by
  classical
  let b := Module.Basis.ofVectorSpace k (I → L)
  choose x hx hf using fun i => simultaneous P.over ho hd P.res (b i)
  have hi := P.lift_independent b.linearIndependent x hx hf
  let _ := hi.finite
  let _ := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex k (I → L))
  exact ⟨(finrank_eq_card_basis b).trans_le hi.fintype_card_le_finrank,Module.Finite.of_basis b⟩

include P in
theorem finite [Nonempty I] (ho : Surjective v) (hd : Injective w) :
    FiniteDimensional k L := by
  let _ := (P.upper ho hd).2
  exact FiniteDimensional.of_injective (LinearMap.const (R := k) (ι := I))
    fun _ _ h => congrFun h (Classical.arbitrary I)

include P in
theorem sum_le [FiniteDimensional k L] (ho : Surjective v) (hd : Injective w) :
    Fintype.card I * finrank k L ≤ finrank K E := by
  simpa only [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul] using
    (P.upper ho hd).1

end Places
end AWC.Valued
