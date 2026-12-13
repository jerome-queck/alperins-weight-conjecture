module

public import AWC.Inertia

/-! # Nonzero invariant vectors for faithful semilinear actions -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Finset
variable {G F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem automorphism_independence (τ : G → F ≃+* F) (h : Function.Injective τ)
    (s : Finset G) (f : G → V) (hz : ∀ a, ∑ i ∈ s, τ i a • f i = 0) :
    ∀ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i s hi ih =>
    have ht (b a : F) : ∑ j ∈ s, τ j a • ((τ j b - τ i b) • f j) = 0 := by
      have he := hz (a*b)
      have he' := congrArg (fun z : V => τ i b • z) (hz a)
      simp only [sum_insert hi,map_mul,smul_add,smul_sum,smul_zero,smul_smul] at he he'
      rw [mul_comm (τ i b)] at he'
      simp only [sub_smul,smul_sub,smul_smul,sum_sub_distrib]
      simp_rw [mul_comm (τ i b)] at he'
      exact sub_eq_zero.mpr (add_left_cancel (he.trans he'.symm))
    have hs (j) (hj : j ∈ s) : f j = 0 := by
      have hn : τ j ≠ τ i := fun e => hi (h e ▸ hj)
      obtain ⟨b,hb⟩ := Function.ne_iff.mp (show (τ j : F → F) ≠ τ i from
        fun he => hn (RingEquiv.ext (congrFun he)))
      exact (smul_eq_zero.mp (ih _ (ht b) _ hj)).resolve_left (sub_ne_zero.mpr hb)
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · have he := hz 1
      simpa only [sum_insert hi,map_one,one_smul,sum_eq_zero hs,add_zero] using he
    exact hs j hj

theorem invariant_vector [Group G] [Fintype G] (τ : G → F ≃+* F) (h : Function.Injective τ)
    (T : G → V ≃+ V) (hm : ∀ g j x, T g (T j x) = T (g*j) x)
    (hs : ∀ g a x, T g (a • x) = τ g a • T g x)
    (x : V) (hx : x ≠ 0) : ∃ y : V, y ≠ 0 ∧ ∀ g, T g y = y := by
  classical
  have ht : ∃ a : F, ∑ g, T g (a • x) ≠ 0 := by
    by_contra! he
    simp only [hs] at he
    exact hx ((T 1).injective ((automorphism_independence τ h univ (fun g => T g x)
      he 1 (mem_univ 1)).trans (map_zero _).symm))
  obtain ⟨a,ha⟩ := ht
  refine ⟨_,ha,fun g => ?_⟩
  simp only [map_sum,hm]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun j => T j (a • x))

end AWC.Curve
