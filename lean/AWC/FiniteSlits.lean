-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.SlitStrips
public import AWC.PunctureBasis

/-! # Connected neighbourhoods at the tip of a slit -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Filter Topology Set
variable {n : ℕ}
namespace Layout
variable (L : Layout n) {z : ℂ} {i k : Fin (n+1)}

theorem box {z : ℂ} {S : Set ℂ} (h : S ∈ 𝓝 z) :
    ∃ a b c d : ℝ, L.x z ∈ Ioo a b ∧ L.y z ∈ Ioo c d ∧
      ∀ w, L.x w ∈ Ioo a b → L.y w ∈ Ioo c d → w ∈ S := by
  have ht : L.p.symm ⁻¹' S ∈ 𝓝 (L.x z,L.y z) := by
    apply L.p.symm.continuous.continuousAt
    change S ∈ 𝓝 (L.mkPoint (L.x z) (L.y z))
    rwa [point_xy]
  rw [nhds_prod_eq] at ht
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_prod_iff.mp ht
  obtain ⟨a,b,hx,hx'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hA
  obtain ⟨c,d,hy,hy'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
  refine ⟨a,b,c,d,hx,hy,fun w hw hw' => ?_⟩
  have : L.mkPoint (L.x w) (L.y w) ∈ S := hAB (a:=(L.x w,L.y w)) ⟨hx' hw,hy' hw'⟩
  rwa [point_xy] at this

theorem other (j : Fin n) :
    ∀ᶠ w in 𝓝 (L.c j), ∀ k : Fin n, L.x w = L.x (L.c k) → k = j := by
  apply eventually_all.mpr
  intro k
  by_cases hk : k = j
  · exact Eventually.of_forall fun _ _ => hk
  filter_upwards [L.cont_x.continuousAt.eventually_ne (L.mono.injective.ne (Ne.symm hk))] with w hw h
  exact (hw h).elim

theorem finite_con (j : Fin n) : ConnectedBasis (side (some (L.c j)) L.U) := by
  intro S hs
  rw [side,around,mem_inf_principal] at hs
  change ∀ᶠ w in 𝓝[≠] L.c j, w ∈ L.U → w ∈ S at hs
  rw [eventually_nhdsWithin_iff] at hs
  have h : ∀ᶠ w in 𝓝 (L.c j), w ∈ L.U → w ∈ S := by
    filter_upwards [hs] with w hw hu
    exact hw (fun e => (L.union.mp (.inl hu)) ⟨j,(show w = L.c j from e).symm⟩) hu
  obtain ⟨a,b,c,d,hx,hy,ht⟩ := L.box (h.and (L.other j))
  obtain ⟨r,hr,hr'⟩ := exists_between hy.2
  let B := {w | L.x w ∈ Ioo a b ∧ L.y w ∈ Ioo c d ∧ w ∈ L.U}
  refine ⟨B,?_,?_,fun w hw => (ht w hw.1 hw.2.1).1 hw.2.2⟩
  · have hb := (L.cont_x.continuousAt.eventually (Ioo_mem_nhds hx.1 hx.2)).and
      (L.cont_y.continuousAt.eventually (Ioo_mem_nhds hy.1 hy.2))
    filter_upwards [hb.filter_mono ((side_le (some (L.c j)) L.U).trans nhdsWithin_le_nhds),
      side_mem (some (L.c j)) L.U] with w hw hu
    exact ⟨hw.1,hw.2,hu⟩
  have htop (u : ℝ) (hu : u ∈ Ioo a b) : L.mkPoint u r ∈ B := by
    have h1 : L.x (L.mkPoint u r) ∈ Ioo a b := by rwa [x_point]
    have h2 : L.y (L.mkPoint u r) ∈ Ioo c d := by rw [y_point];exact ⟨hy.1.trans hr,hr'⟩
    refine ⟨h1,h2,?_⟩
    rw [memU,y_point]
    exact ⟨(L.bounds j).1.trans hr,fun k hk => by rw [(ht _ h1 h2).2 _ hk]; exact hr⟩
  suffices ContractibleSpace B from isPreconnected_iff_preconnectedSpace.mpr inferInstance
  apply contract_level L.p B (L.x (L.c j)) r (htop _ hx)
  · intro w hw s t hs ht' e
    change L.mkPoint (L.x w) (s*L.y w+t*r) ∈ B
    simp only [B,mem_ofPred,x_point,y_point,memU]
    refine ⟨hw.1,⟨blend_gt hs ht' e hw.2.1.1 (hy.1.trans hr),
      blend_lt hs ht' e hw.2.1.2 hr'⟩,blend_gt hs ht' e hw.2.2.1
        ((L.bounds j).1.trans hr),fun k hk => ?_⟩
    rw [(ht w hw.1 hw.2.1).2 _ hk]
    exact blend_gt hs ht' e (hw.2.2.2 j (by rwa [← (ht w hw.1 hw.2.1).2 _ hk])) hr
  · intro w hw s t hs ht' e
    exact htop _ ⟨blend_gt hs ht' e hw.1.1 hx.1,blend_lt hs ht' e hw.1.2 hx.2⟩

end Layout
end AWC.Sphere
