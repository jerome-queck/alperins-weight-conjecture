-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.FiniteSlits
public import AWC.SphereComparison

/-! # Generating the monodromy by planar cuts -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Filter Topology Set
variable {n : ℕ}

/-! ## Exactly the adjacent strips accumulate at a finite puncture -/

section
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

end

/-! ## Connected bases at infinity for the cut regions -/

section
section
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

end

/-! ## Exactly the extreme strips meet infinity -/

namespace Layout
variable (L : Layout n) {z : ℂ} {i k : Fin (n+1)}

theorem high_strip {K : ℝ} (hk : ∀ j, |L.x (L.c j)| < K) (hy : |L.y z| < L.M)
    (hx : K < L.x z) : z ∈ L.strip (Fin.last n) :=
  ⟨hy,fun j => ⟨fun _ => (lt_of_abs_lt (hk j)).trans hx,fun h => (j.isLt.not_ge h).elim⟩⟩

theorem low_strip {K : ℝ} (hk : ∀ j, |L.x (L.c j)| < K) (hy : |L.y z| < L.M)
    (hx : K < -L.x z) : z ∈ L.strip 0 :=
  ⟨hy,fun j => ⟨fun h => (Nat.not_lt_zero _ h).elim,fun _ =>
    (show L.x z < -K by linarith).trans (neg_lt_of_abs_lt (hk j))⟩⟩

theorem inf_near :
    ∀ᶠ z in side none (L.U ∩ L.D), z ∈ L.strip (Fin.last n) ∨ z ∈ L.strip 0 := by
  obtain ⟨K,hK,hk,_⟩ := L.far (S:=univ) univ_mem
  filter_upwards [(side_le _ _) (L.outside_mem K),side_mem _ _] with z hz h
  have hy := (L.inter.mp h).1
  have hx : K < |L.x z| := hz.resolve_right (hy.trans hK).not_gt
  exact (lt_abs.mp hx).imp (L.high_strip hk hy) (L.low_strip hk hy)

theorem inf_left : (side none (L.strip (Fin.last n))).NeBot := by
  apply (frequently_iff_neBot (l:=around none) (p:=fun z => z ∈ L.strip (Fin.last n))).mp
  apply frequently_iff.mpr
  intro S hs
  obtain ⟨K,_,hk,h⟩ := L.far hs
  let z := L.mkPoint (K+1) 0
  have hx : K < L.x z := by simp [z]
  exact ⟨z,h (.inl (hx.trans_le (le_abs_self _))),L.high_strip hk (by simpa [z] using L.pos) hx⟩

theorem inf_right : (side none (L.strip 0)).NeBot := by
  apply (frequently_iff_neBot (l:=around none) (p:=fun z => z ∈ L.strip 0)).mp
  apply frequently_iff.mpr
  intro S hs
  obtain ⟨K,_,hk,h⟩ := L.far hs
  let z := L.mkPoint (-(K+1)) 0
  have hx : K < -L.x z := by simp [z]
  exact ⟨z,h (.inl (lt_abs.mpr (.inr hx))),L.low_strip hk (by simpa [z] using L.pos) hx⟩

end Layout

end

/-! ## A generating tuple of cyclic inertia groups on the complex sphere -/

namespace Layout
variable (L : Layout n) {z : ℂ} {i k : Fin (n+1)}

def q : Fin (n+1) → Option ℂ := Fin.snoc (α:=fun _ => Option ℂ) (some ∘ L.c) none

@[simp] theorem q_cast (j : Fin n) : L.q j.castSucc = some (L.c j) := Fin.snoc_castSucc _ _ _
@[simp] theorem infinity : L.q (Fin.last n) = none := Fin.snoc_last _ _

theorem distinct : Injective L.q := by
  intro i k
  cases i using Fin.lastCases <;> cases k using Fin.lastCases <;> simp [L.inj.eq_iff]

theorem q_range : some z ∈ range L.q ↔ z ∈ range L.c := by
  constructor
  · rintro ⟨i,hi⟩
    cases i using Fin.lastCases
    · simp at hi
    · rename_i j
      rw [q_cast] at hi
      exact ⟨j,Option.some.inj hi⟩
  rintro ⟨j,rfl⟩
  exact ⟨_,L.q_cast j⟩

def atlas : Atlas n where
  q := L.q
  U := L.U
  D := L.D
  strip := L.strip
  distinct := L.distinct
  infinity := L.infinity
  openU := L.openU
  openD := L.openD
  plane _ := L.union.trans (not_congr L.q_range.symm)
  overlap _ := L.overlap
  conU j := by
    cases j using Fin.lastCases <;> simp only [infinity,q_cast]
    · exact L.inf_con
    exact L.finite_con _
  conD j := by
    cases j using Fin.lastCases <;> simp only [infinity,q_cast]
    · exact L.flip.inf_con
    exact L.flip.finite_con _
  left j := by
    cases j using Fin.lastCases <;> simp only [infinity,q_cast]
    · exact L.inf_left
    exact L.finite_left _
  right j := by
    cases j using Fin.lastCases <;> simp only [infinity,q_cast,advance_last,advance_cast]
    · exact L.inf_right
    exact L.finite_right _
  near j := by
    cases j using Fin.lastCases <;> simp only [infinity,q_cast,advance_last,advance_cast]
    · exact L.inf_near
    exact L.finite_near _
  scU := L.scU
  scD := L.scD
  openStrip := L.open_strip
  connectedStrip := L.con_strip
  unique := L.unique

end Layout

theorem atlases : HasAtlases := by
  intro T ht
  obtain ⟨n,L,rfl⟩ := layout_exists T ht
  exact ⟨n,L.atlas,fun _ hz => L.q_range.mpr hz⟩

theorem systems : Arithmetic.Systems ℂ Base := atlases.systems

end AWC.Sphere
