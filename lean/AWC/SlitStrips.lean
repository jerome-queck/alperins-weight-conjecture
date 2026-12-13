module

public import AWC.SlitDomain

/-! # The open strips common to the two cut regions -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Filter Topology Set
variable {n : ℕ}
namespace Layout
variable (L : Layout n) {z : ℂ} {i k : Fin (n+1)}

def strip (i : Fin (n+1)) : Set ℂ := {z | |L.y z| < L.M ∧ ∀ j : Fin n,
  (j.val < i.val → L.x (L.c j) < L.x z) ∧ (i.val ≤ j.val → L.x z < L.x (L.c j))}

theorem overlap : z ∈ L.U ∩ L.D ↔ ∃ i, z ∈ L.strip i := by
  classical
  rw [L.inter]
  constructor
  · rintro ⟨hy,hx⟩
    let p (i : ℕ) := ∀ j : Fin n, i ≤ j.val → L.x z < L.x (L.c j)
    have hn : p n := fun j h => (j.isLt.not_ge h).elim
    have he : ∃ i, p i := ⟨_,hn⟩
    refine ⟨⟨Nat.find he,Nat.lt_succ_of_le (Nat.find_min' he hn)⟩,hy,fun j =>
      ⟨fun hj => ?_,Nat.find_spec he j⟩⟩
    refine lt_of_not_ge fun h => Nat.find_min he hj ?_
    intro k hk
    exact (lt_of_le_of_ne h (hx j)).trans_le (L.mono.monotone (Fin.mk_le_mk.mpr hk))
  rintro ⟨i,hy,h⟩
  refine ⟨hy,fun j => ?_⟩
  rcases lt_or_ge j.val i.val with hj|hj
  · exact (h j).1 hj |>.ne'
  exact ((h j).2 hj).ne

theorem unique (hi : z ∈ L.strip i) (hk : z ∈ L.strip k) : i = k := by
  suffices ∀ a b : Fin (n+1), z ∈ L.strip a → z ∈ L.strip b → a ≤ b from
    le_antisymm (this _ _ hi hk) (this _ _ hk hi)
  intro a b ha hb
  by_contra! h
  have h' : b.val < a.val := h
  let j : Fin n := ⟨b.val,by omega⟩
  exact ((ha.2 j).1 h').not_ge ((hb.2 j).2 le_rfl).le

theorem open_strip (i : Fin (n+1)) : IsOpen (L.strip i) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  refine (L.cont_y.abs.continuousAt.eventually (gt_mem_nhds hz.1)).and
    (eventually_all.mpr fun j => ?_)
  rcases lt_or_ge j.val i.val with h|h
  · filter_upwards [L.cont_x.continuousAt.eventually (lt_mem_nhds ((hz.2 j).1 h))] with w hw
    exact ⟨fun _ => hw,fun h' => (h.not_ge h').elim⟩
  filter_upwards [L.cont_x.continuousAt.eventually (gt_mem_nhds ((hz.2 j).2 h))] with w hw
  exact ⟨fun h' => (h.not_gt h').elim,fun _ => hw⟩

theorem con_strip (i : Fin (n+1)) : IsPreconnected (L.strip i) := by
  rcases (L.strip i).eq_empty_or_nonempty with h|⟨w,hw⟩
  · rw [h]; exact isPreconnected_empty
  suffices ContractibleSpace (L.strip i) from isPreconnected_iff_preconnectedSpace.mpr inferInstance
  apply contract_level L.p (L.strip i) (L.x w) (L.y w)
  · change L.mkPoint (L.x w) (L.y w) ∈ L.strip i
    rwa [point_xy]
  · intro z hz a b ha hb e
    change L.mkPoint (L.x z) (a*L.y z+b*L.y w) ∈ L.strip i
    simp only [strip,mem_ofPred,y_point,x_point,abs_lt]
    exact ⟨⟨blend_gt ha hb e (abs_lt.mp hz.1).1 (abs_lt.mp hw.1).1,
      blend_lt ha hb e (abs_lt.mp hz.1).2 (abs_lt.mp hw.1).2⟩,hz.2⟩
  · intro z hz a b ha hb e
    change L.mkPoint (a*L.x z+b*L.x w) (L.y w) ∈ L.strip i
    simp only [strip,mem_ofPred,y_point,x_point]
    exact ⟨hw.1,fun j => ⟨fun h => blend_gt ha hb e ((hz.2 j).1 h) ((hw.2 j).1 h),
      fun h => blend_lt ha hb e ((hz.2 j).2 h) ((hw.2 j).2 h)⟩⟩

end Layout
end AWC.Sphere
