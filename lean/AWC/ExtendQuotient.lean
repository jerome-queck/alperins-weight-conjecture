module

public import AWC.SmallStabilizer
public import AWC.Reduction

/-! # Extension of a quotient by killing a stabilizing p-subgroup -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Subgroup MulAction
variable {G J Λ Θ X : Type*} [Group G] [Group J] [Group Λ] [Group Θ]
    {p b j : ℕ}
variable {M N : Subgroup J} [N.Normal] {φ : N →* G} {ι : Λ →* J}

def Invariant (φ : N →* G) (M : Subgroup J) : Prop :=
  ∀ x ∈ M, ∀ y : N, φ (MulAut.conjNormal x y) = φ y

theorem Invariant.kills (hi : Invariant φ M) (ho : Surjective φ)
    (hc : CoreFree p G) (hp : IsPGroup p M) (x : N) (hx : x.val ∈ M) : φ x = 1 := by
  let L := M.comap N.subtype
  have hl : IsPGroup p L := hp.comap_of_injective _ N.subtype_injective
  have he : L.map φ ≤ center G := by
    rintro _ ⟨z,hz,rfl⟩
    apply mem_center_iff.mpr
    intro g
    obtain ⟨y,rfl⟩ := ho g
    have hr := hi z.val hz y
    rw [MulAut.conjNormal_val,MulAut.conj_apply,map_mul,map_mul,map_inv] at hr
    exact (mul_inv_eq_iff_eq_mul.mp hr).symm
  have hz := hc _ (normal_of_le_center he) (hl.map φ)
  have h : φ x ∈ L.map φ := ⟨x,hx,rfl⟩
  rwa [hz,mem_bot] at h

structure Enlarges (ι : Λ →* J) (M : Subgroup J) (φ : N →* G) (ψ : Λ →* G) : Prop where
  full : ι.range = N ⊔ M
  agrees : ∀ (g : Λ) (n : N) (m : M), ι g = n.val*m.val → ψ g = φ n

theorem decompose (h : ι.range = N ⊔ M) (g : Λ) :
    ∃ (n : N) (m : M), ι g = n.val*m.val := by
  have ht : ι g ∈ N ⊔ M := by rw [← h];exact ⟨g,rfl⟩
  obtain ⟨n,hn,m,hm,he⟩ := mem_sup_of_normal_left.mp ht
  exact ⟨⟨n,hn⟩,⟨m,hm⟩,he.symm⟩

theorem enlarge (h : ι.range = N ⊔ M) (hi : Invariant φ M) (ho : Surjective φ)
    (hc : CoreFree p G) (hp : IsPGroup p M) : ∃ ψ, Enlarges ι M φ ψ := by
  choose n m he using decompose h
  have heq (g : Λ) (x : N) (y : M) (e : ι g = x.val*y.val) : φ (n g) = φ x := by
    have ht : (x⁻¹*n g).val = y.val*(m g).val⁻¹ := by
      rw [Subgroup.coe_mul,Subgroup.coe_inv,eq_mul_inv_iff_mul_eq,mul_assoc,← he,e,inv_mul_cancel_left]
    have hk := hi.kills ho hc hp (x⁻¹*n g) (by rw [ht];exact M.mul_mem y.property (M.inv_mem (m g).property))
    rwa [map_mul,map_inv,inv_mul_eq_one,eq_comm] at hk
  refine ⟨{ toFun := fun g => φ (n g)
            map_one' := (heq 1 1 1 (by simp)).trans (map_one _)
            map_mul' := ?_ },h,heq⟩
  intro g f
  rw [heq (g*f) (n g * MulAut.conjNormal (m g).val (n f)) (m g * m f) (by
    rw [map_mul,he,he,Subgroup.coe_mul,Subgroup.coe_mul,MulAut.conjNormal_apply]
    group),map_mul,hi _ (m g).property]

namespace Enlarges
variable {ψ : Λ →* G} (h : Enlarges ι M φ ψ)
include h
omit [N.Normal]

theorem on_normal (x : Λ) (n : N) (he : ι x = n.val) : ψ x = φ n :=
  h.agrees x n 1 (by simpa using he)

theorem kills (x : Λ) (hx : ι x ∈ M) : ψ x = 1 :=
  (h.agrees x 1 ⟨_,hx⟩ (by simp)).trans (map_one _)

theorem onto (ho : Surjective φ) : Surjective ψ := by
  intro g
  obtain ⟨n,rfl⟩ := ho g
  have ht : n.val ∈ ι.range := by rw [h.full];exact (le_sup_left : N ≤ N ⊔ M) n.property
  obtain ⟨x,hx⟩ := ht
  exact ⟨x,h.on_normal x n hx⟩

end Enlarges
end AWC.Arithmetic
