module

public import AWC.FiniteSlits

/-! # Exactly the adjacent strips accumulate at a finite puncture -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Filter Topology Set
variable {n : ℕ}
namespace Layout
variable (L : Layout n) {z : ℂ} {i k : Fin (n+1)}

theorem split_near (j : Fin n) :
    ∀ᶠ w in 𝓝 (L.c j), (L.x w < L.x (L.c j) → w ∈ L.strip j.castSucc) ∧
      (L.x (L.c j) < L.x w → w ∈ L.strip j.succ) := by
  have h (k : Fin n) : ∀ᶠ w in 𝓝 (L.c j),
      (k < j → L.x (L.c k) < L.x w) ∧ (j < k → L.x w < L.x (L.c k)) := by
    rcases lt_trichotomy k j with h|rfl|h
    · filter_upwards [L.cont_x.continuousAt.eventually (lt_mem_nhds (L.mono h))] with w hw
      exact ⟨fun _ => hw,fun h' => (h.not_gt h').elim⟩
    · simp
    filter_upwards [L.cont_x.continuousAt.eventually (gt_mem_nhds (L.mono h))] with w hw
    exact ⟨fun h' => (h.not_gt h').elim,fun _ => hw⟩
  filter_upwards [eventually_all.mpr h,
    L.cont_y.abs.continuousAt.eventually (gt_mem_nhds (L.bound j))] with w hw hy
  constructor
  · exact fun hx => ⟨hy,fun k => ⟨(hw k).1,fun hk =>
      hx.trans_le (L.mono.monotone (show j ≤ k from hk))⟩⟩
  · exact fun hx => ⟨hy,fun k => ⟨fun hk =>
      (L.mono.monotone (show k ≤ j from Nat.le_of_lt_succ hk)).trans_lt hx,(hw k).2⟩⟩

theorem finite_near (j : Fin n) :
    ∀ᶠ z in side (some (L.c j)) (L.U ∩ L.D), z ∈ L.strip j.castSucc ∨ z ∈ L.strip j.succ := by
  filter_upwards [side_mem _ _,(L.split_near j).filter_mono
    ((side_le (some (L.c j)) (L.U ∩ L.D)).trans nhdsWithin_le_nhds)] with z hz h
  exact ((L.inter.mp hz).2 j).lt_or_gt.imp h.1 h.2

theorem push_side (j : Fin n) (S : Set ℂ) (F : Filter ℝ) [NeBot F]
    (he : F ≤ 𝓝 (L.x (L.c j))) (T : Set ℝ) (hm : T ∈ F) (hn : ∀ t ∈ T, t ≠ L.x (L.c j))
    (hu : ∀ᶠ w in 𝓝 (L.c j), L.x w ∈ T → w ∈ S) :
    (side (some (L.c j)) S).NeBot := by
  let f (t : ℝ) := L.mkPoint t (L.y (L.c j))
  have ht : Tendsto f F (𝓝 (L.c j)) := by
    have hc : Continuous f := by unfold f mkPoint;fun_prop
    have h := hc.continuousAt.tendsto (x:=L.x (L.c j))
    simpa only [f,point_xy] using h.mono_left he
  have hne : ∀ᶠ t in F, f t ≠ L.c j := by
    filter_upwards [hm] with t h e
    exact hn t h ((L.x_point _ _).symm.trans (congrArg L.x e))
  have hm' : ∀ᶠ t in F, L.x (f t) ∈ T := by
    simpa only [f,x_point] using (show ∀ᶠ t in F, t ∈ T from hm)
  exact (tendsto_inf.mpr (show Tendsto f F (𝓝[≠] L.c j) ∧ Tendsto f F (𝓟 S) from
    ⟨tendsto_inf.mpr ⟨ht,tendsto_principal.mpr hne⟩,tendsto_principal.mpr
      (hm'.mp (ht.eventually hu))⟩)).neBot

theorem finite_left (j : Fin n) : (side (some (L.c j)) (L.strip j.castSucc)).NeBot :=
  L.push_side j _ (𝓝[<] L.x (L.c j)) nhdsWithin_le_nhds _ self_mem_nhdsWithin
    (fun _ h => ne_of_lt h) ((L.split_near j).mono fun _ h => h.1)

theorem finite_right (j : Fin n) : (side (some (L.c j)) (L.strip j.succ)).NeBot :=
  L.push_side j _ (𝓝[>] L.x (L.c j)) nhdsWithin_le_nhds _ self_mem_nhdsWithin
    (fun _ h => ne_of_gt h) ((L.split_near j).mono fun _ h => h.2)

end Layout
end AWC.Sphere
