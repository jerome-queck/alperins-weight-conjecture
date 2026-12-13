module

public import Block.Statement

/-! # Existence and uniqueness of the selected block -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
variable {k G : Type u} [Field k] [Group G] {E F : k[G]}

def blockRank (E : k[G]) : ℕ := Module.finrank k (LinearMap.range (LinearMap.mulLeft k E))

theorem blockRank_rigid [Finite G] (hf : IsIdempotentElem F) (he : Central E)
    (h : F * E = F) (hd : blockRank E ≤ blockRank F) : F = E := by
  have hl : LinearMap.range (LinearMap.mulLeft k F) ≤ LinearMap.range (LinearMap.mulLeft k E) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨F*x,show E*(F*x) = F*x by rw [← mul_assoc,he F,h]⟩
  have hm : E ∈ LinearMap.range (LinearMap.mulLeft k F) := by
    rw [Submodule.eq_of_le_of_finrank_le hl hd]
    exact ⟨1,mul_one E⟩
  obtain ⟨x,hx⟩ := hm
  change F*x = E at hx
  rw [← h,← hx,← mul_assoc,hf.eq]

theorem IsBlock.eq_of_overlap (h : IsBlock E) (g : IsBlock F) (hne : E*F ≠ 0) : E = F := by
  have hi := IsIdempotentElem.mul_of_commute (show Commute E F from h.central F)
    h.idempotent g.idempotent
  have h1 := h.primitive _ (h.central.mul g.central) hi (by
    rw [mul_assoc,g.central E,← mul_assoc,h.idempotent.eq])
  have h2 := g.primitive _ (h.central.mul g.central) hi (by rw [mul_assoc,g.idempotent.eq])
  exact (h1.resolve_left hne).symm.trans (h2.resolve_left hne)

variable [Finite G]

/-- A unital, multiplicative test on the centre taking idempotents to zero or
one selects a unique block. -/
theorem unique_block {A : Type*} [Ring A] [Nontrivial A] (L : k[G] →+ A) (h1 : L 1 = 1)
    (hm : ∀ b c : k[G], Central b → Central c → L (b*c) = L b * L c)
    (hz : ∀ b : k[G], Central b → IsIdempotentElem b → L b = 1 ∨ L b = 0) :
    ∃! E : k[G], IsBlock E ∧ L E = 1 := by
  let T (n : ℕ) := ∃ E : k[G], Central E ∧ IsIdempotentElem E ∧ L E = 1 ∧ blockRank E = n
  have h : ∃ n, T n := ⟨_,1,central_one,.one,h1,rfl⟩
  obtain ⟨E,he,hi,hl,hr⟩ := Nat.find_spec h
  have min (b : k[G]) (cb : Central b) (ib : IsIdempotentElem b) (lb : L b = 1)
      (hb : b * E = b) : b = E :=
    blockRank_rigid ib he hb (hr.trans_le (Nat.find_min' h ⟨b,cb,ib,lb,rfl⟩))
  have hs : IsBlock E := by
    refine ⟨he,hi,fun e => one_ne_zero (hl.symm.trans (by rw [e,map_zero])),?_⟩
    intro F cf i f
    rcases hz F cf i with x|x
    · exact Or.inr (min F cf i x f)
    have eq := min (E-F) (he.sub cf) (i.sub hi f ((he F).trans f))
      (by rw [map_sub,hl,x,sub_zero]) (by rw [sub_mul,hi.eq,f])
    exact Or.inl (sub_eq_self.mp eq)
  refine ⟨E,⟨hs,hl⟩,?_⟩
  rintro F ⟨hf,lf⟩
  apply hf.eq_of_overlap hs
  intro h0
  have hu := hm F E hf.central he
  rw [h0,map_zero,lf,hl,one_mul] at hu
  exact zero_ne_one hu

end AWC.Block
