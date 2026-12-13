module

public import AWC.BallField

/-! # A maximal immediate intermediate field meets every nest met by the ambient field -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Polynomial IntermediateField
variable {K L Γ I : Type*} [Field K] [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation L Γ}

def Immediate (v : Valuation L Γ) (M : IntermediateField K L) : Prop :=
  ∀ y ∈ M, y ≠ 0 → ∃ b : K, Approx v y (algebraMap K L b)

theorem immediate_bot (v : Valuation L Γ) : Immediate v (⊥ : IntermediateField K L) := by
  intro y hy hn
  obtain ⟨b,hb⟩ := mem_bot.mp hy
  exact ⟨b,by rw [hb];exact Approx.refl hn⟩

theorem maximal_immediate (v : Valuation L Γ) (K : Type*) [Field K] [Algebra K L] :
    ∃ M : IntermediateField K L, Maximal (Immediate v) M := by
  have hc (s : Set (IntermediateField K L)) (hs : s ⊆ {M | Immediate v M})
      (h : IsChain (· ≤ ·) s) (x : IntermediateField K L) (hx : x ∈ s) :
      ∃ M ∈ {M | Immediate v M}, ∀ N ∈ s, N ≤ M := by
    let _ : Nonempty s := ⟨⟨x,hx⟩⟩
    let t : s → IntermediateField K L := Subtype.val
    have hd : Directed (· ≤ ·) t := fun i j => by
      obtain ⟨k,hk,hi,hj⟩ := h.directedOn _ i.property _ j.property
      exact ⟨⟨k,hk⟩,hi,hj⟩
    refine ⟨⨆ i, t i,?_,fun N hN => le_iSup t ⟨N,hN⟩⟩
    intro y hy
    change y ∈ (↑(⨆ i, t i) : Set L) at hy
    rw [coe_iSup_of_directed hd] at hy
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
    exact (show Immediate v i.val from hs i.property) y hi
  obtain ⟨M,_,hM⟩ := zorn_le_nonempty₀ _ hc ⊥ (immediate_bot v)
  exact ⟨M,hM⟩

theorem maximal_meets [IsAlgClosed L] [Nonempty I] {M : IntermediateField K L}
    (hM : Maximal (Immediate v) M) {a : I → M} {r : I → Γ}
    (h : ∃ x, Inside v a r x) : ∃ x : M, Inside v a r x.val := by
  obtain ⟨y,hy,ht⟩ := immediate_point h
  let N := M⟮y⟯.restrictScalars K
  have hn : Immediate v N := by
    intro z hz hz'
    obtain ⟨b,hb⟩ := ht z hz hz'
    obtain ⟨c,hc⟩ := hM.prop b.val b.property hb.right
    exact ⟨c,hb.trans hc⟩
  have hle : N ≤ M := hM.le_of_ge hn fun z hz =>
    M⟮y⟯.algebraMap_mem (⟨z,hz⟩ : M)
  exact ⟨⟨y,hle (mem_adjoin_simple_self M y)⟩,hy⟩

end AWC.Valued
