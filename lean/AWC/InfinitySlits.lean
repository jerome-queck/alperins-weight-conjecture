module

public import AWC.FiniteSlits

/-! # Connected bases at infinity for the cut regions -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Filter Topology Set
variable {n : ℕ}
namespace Layout
variable (L : Layout n) {z : ℂ} {i k : Fin (n+1)}

def outside (K : ℝ) : Set ℂ := {z | K < |L.x z| ∨ K < |L.y z|}

theorem outside_mem (K : ℝ) : L.outside K ∈ around none := by
  rw [around,Metric.cobounded_eq_cocompact]
  have h := ((isCompact_Icc (a:=-K) (b:=K)).prod (isCompact_Icc (a:=-K) (b:=K))).image
    L.p.symm.continuous
  refine mem_of_superset h.compl_mem_cocompact ?_
  intro z hz
  by_contra hn
  change ¬ (K < |L.x z| ∨ K < |L.y z|) at hn
  push Not at hn
  exact hz ⟨(L.x z,L.y z),⟨abs_le.mp hn.1,abs_le.mp hn.2⟩,L.point_xy _⟩

theorem far {S : Set ℂ} (hs : S ∈ around none) :
    ∃ K : ℝ, L.M < K ∧ (∀ j, |L.x (L.c j)| < K) ∧ L.outside K ⊆ S := by
  rw [around,Metric.cobounded_eq_cocompact] at hs
  obtain ⟨T,ht,h⟩ := mem_cocompact.mp hs
  have hu := ht.union (finite_range L.c).isCompact
  obtain ⟨a,ha⟩ := hu.bddAbove_image L.cont_x.abs.continuousOn
  obtain ⟨b,hb⟩ := hu.bddAbove_image L.cont_y.abs.continuousOn
  obtain ⟨K,hK⟩ := exists_gt (max L.M (max a b))
  rw [max_lt_iff,max_lt_iff] at hK
  refine ⟨K,hK.1,fun j => (ha ⟨_,.inr (mem_range_self j),rfl⟩).trans_lt hK.2.1,?_⟩
  intro z hz
  apply h
  intro hz'
  exact hz.elim (fun h' => h'.not_ge ((ha ⟨z,.inl hz',rfl⟩).trans hK.2.1.le))
    (fun h' => h'.not_ge ((hb ⟨z,.inl hz',rfl⟩).trans hK.2.2.le))

theorem inf_con : ConnectedBasis (side none L.U) := by
  intro S hs
  rw [side,mem_inf_principal] at hs
  obtain ⟨K,hK,_,ht⟩ := L.far hs
  let B := L.outside K ∩ L.U
  refine ⟨B,inter_mem ((side_le _ _) (L.outside_mem K)) (side_mem _ _),?_,
    fun _ hz => ht hz.1 hz.2⟩
  have htop {z : ℂ} (h : K < L.y z) : z ∈ B :=
    ⟨.inr (h.trans_le (le_abs_self _)),L.above (hK.trans h).le⟩
  suffices ContractibleSpace B from isPreconnected_iff_preconnectedSpace.mpr inferInstance
  apply contract_level L.p B 0 (K+1)
  · apply htop; simp [y]
  · intro w hw s t hs ht e
    change L.mkPoint (L.x w) (s*L.y w+t*(K+1)) ∈ B
    have hr := hK.trans (lt_add_one K)
    have hy := hw.2.1
    refine ⟨?_,?_⟩
    · simp only [outside,mem_ofPred,x_point,y_point]
      rcases hw.1 with h|h
      · exact .inl h
      right
      have h' : K < L.y w := (lt_abs.mp h).resolve_right (by linarith)
      exact (blend_gt hs ht e h' (lt_add_one K)).trans_le (le_abs_self _)
    · rw [memU,x_point,y_point]
      exact ⟨blend_gt hs ht e hy ((neg_lt_self L.pos).trans hr),
        fun j hj => blend_gt hs ht e (hw.2.2 j hj) ((L.bounds j).2.trans hr)⟩
  · intro w hw s t hs ht e
    apply htop; simp [y]

end Layout
end AWC.Sphere
