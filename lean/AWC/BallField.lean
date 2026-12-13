module

public import AWC.BallPolynomial

/-! # Choosing a point which generates an immediate extension -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Polynomial IntermediateField
variable {K L Γ I : Type*} [Field K] [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation L Γ}

variable {a : I → K} {r : I → Γ} [Nonempty I] [IsAlgClosed L]

theorem approx_point (h : ∃ x, Inside v a r x) :
    ∃ y, Inside v a r y ∧ ∀ f : K[X], aeval y f ≠ 0 →
      ∃ c : K, Approx v (aeval y f) (algebraMap K L c) := by
  classical
  let test (n : ℕ) := ∃ f : K[X], f ≠ 0 ∧ f.natDegree = n ∧ ∃ z, Inside v a r z ∧ aeval z f = 0
  by_cases ht : ∃ n, test n
  · obtain ⟨f,hf,hd,y,hy,he⟩ := Nat.find_spec ht
    refine ⟨y,hy,fun g hg => ?_⟩
    have hm : aeval y (g%f) = aeval y g := by
      simpa only [map_add,map_mul,he,zero_mul,add_zero] using
        congrArg (aeval y) (EuclideanDomain.mod_add_div g f)
    have hn : g%f ≠ 0 := fun h₀ => hg (hm.symm.trans (by rw [h₀,map_zero]))
    rw [← hm]
    apply hy.approx_eval hn
    intro z hz h₀
    have hlt := natDegree_lt_natDegree hn (degree_mod_lt g hf)
    rw [hd] at hlt
    exact Nat.find_min ht hlt ⟨_,hn,rfl,z,hz,h₀⟩
  obtain ⟨x,hx⟩ := h
  refine ⟨x,hx,fun f hf => ?_⟩
  have hn : f ≠ 0 := fun e => hf (by rw [e,map_zero])
  exact hx.approx_eval hn (fun z hz he => ht ⟨_,_,hn,rfl,z,hz,he⟩)

theorem immediate_point (h : ∃ x, Inside v a r x) :
    ∃ y, Inside v a r y ∧ ∀ z ∈ K⟮y⟯, z ≠ 0 →
      ∃ c : K, Approx v z (algebraMap K L c) := by
  obtain ⟨y,hy,hf⟩ := approx_point h
  refine ⟨y,hy,fun z hz hn => ?_⟩
  obtain ⟨f,g,rfl⟩ := (mem_adjoin_simple_iff K z).mp hz
  obtain ⟨b,hb⟩ := hf f (fun e => hn (by rw [e,zero_div]))
  obtain ⟨c,hc⟩ := hf g (fun e => hn (by rw [e,div_zero]))
  exact ⟨b/c,by rw [map_div₀]; exact hb.div hc⟩

end AWC.Valued
