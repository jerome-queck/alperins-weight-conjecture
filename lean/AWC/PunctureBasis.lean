-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Tactic.Group
public import TauCeti.Analysis.Normed.Module.Connected

/-! # Cuts and punctured neighbourhoods on the sphere -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Filter Topology
open Set
open scoped Classical
def region (U : Set ℂ) := (cofinite : Filter ℂ) ⊓ 𝓟 U

theorem region_le (U : Set ℂ) : region U ≤ cofinite := inf_le_left
theorem region_mem (U : Set ℂ) : ∀ᶠ z in region U, z ∈ U :=
  mem_inf_of_right (mem_principal_self U)
theorem region_mono {U W : Set ℂ} (h : W ⊆ U) : region W ≤ region U :=
  inf_le_inf_left _ (principal_mono.mpr h)

/-! ## Local coordinates at finite points and infinity -/

open Bornology (cobounded)

def around : Option ℂ → Filter ℂ
  | none => cobounded ℂ
  | some c => 𝓝[≠] c

instance around_ne (q : Option ℂ) : (around q).NeBot := by
  cases q <;> unfold around <;> infer_instance

theorem around_le (q : Option ℂ) : around q ≤ cofinite := by
  cases q with
  | none => exact Bornology.le_cofinite ℂ
  | some c => exact nhdsNE_le_cofinite c

def loc : Option ℂ → ℂ → ℂ
  | none => Inv.inv
  | some c => (· - c)

def unc : Option ℂ → ℂ → ℂ
  | none => Inv.inv
  | some c => (· + c)

@[simp] theorem loc_unc (q : Option ℂ) (z : ℂ) : loc q (unc q z) = z := by
  cases q <;> simp [loc,unc]

@[simp] theorem unc_loc (q : Option ℂ) (z : ℂ) : unc q (loc q z) = z := by
  cases q <;> simp [loc,unc]

theorem tendsto_loc (q : Option ℂ) : Tendsto (loc q) (around q) (𝓝[≠] 0) := by
  cases q with
  | none => exact tendsto_inv₀_cobounded'
  | some c =>
    rw [around,loc,tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s:={c}ᶜ) ((tendsto_id (x:=𝓝 c)).sub_const c))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_ne_zero.mpr hx

theorem tendsto_unc (q : Option ℂ) : Tendsto (unc q) (𝓝[≠] 0) (around q) := by
  cases q with
  | none => exact tendsto_inv₀_nhdsNE_zero
  | some c =>
    rw [around,unc,tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s:={(0:ℂ)}ᶜ)
        ((tendsto_id (x:=𝓝 (0:ℂ))).add_const c))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun he => hx (add_right_cancel (he.trans (zero_add c).symm))

theorem tendsto_around_iff {q : Option ℂ} {f : ℂ → ℂ} {l : Filter ℂ} :
    Tendsto f (around q) l ↔ Tendsto (f ∘ unc q) (𝓝[≠] 0) l := by
  refine ⟨fun h => h.comp (tendsto_unc q),fun h => ?_⟩
  simpa [Function.comp_def] using h.comp (tendsto_loc q)

def ConnectedBasis (l : Filter ℂ) : Prop :=
  ∀ U ∈ l, ∃ B ∈ l, IsPreconnected B ∧ B ⊆ U

/-! ## Gluing two branches -/

variable {q : Option ℂ} {U D B : Set ℂ} {f g : ℂ → ℂ}

def side (q : Option ℂ) (U : Set ℂ) := around q ⊓ 𝓟 U

theorem side_le (q : Option ℂ) (U : Set ℂ) : side q U ≤ around q := inf_le_left

theorem side_region (q : Option ℂ) (U : Set ℂ) : side q U ≤ region U :=
  inf_le_inf_right _ (around_le q)

theorem side_mem (q : Option ℂ) (U : Set ℂ) : ∀ᶠ z in side q U, z ∈ U :=
  (region_mem U).filter_mono (side_region q U)

theorem side_mono (q : Option ℂ) (h : B ⊆ U) : side q B ≤ side q U :=
  inf_le_inf_left _ (principal_mono.mpr h)

theorem side_sup (h : ∀ᶠ z in around q, z ∈ U ∪ D) : side q U ⊔ side q D = around q := by
  rw [side,side,← inf_sup_left,sup_principal,inf_eq_left]
  exact le_principal_iff.mpr h

theorem around_local {p : ℂ → Prop} (h : ∀ᶠ z in around q, p z) :
    ∀ᶠ z in around q, ∀ᶠ w in 𝓝 z, p w := by
  cases q with
  | some c => exact eventually_nhdsNE_eventually_nhds_iff.mpr h
  | none =>
    rw [around,Metric.cobounded_eq_cocompact] at h ⊢
    obtain ⟨K,hk,hs⟩ := mem_cocompact.mp h
    filter_upwards [hk.compl_mem_cocompact] with z hz
    exact mem_of_superset (hk.isClosed.isOpen_compl.mem_nhds hz) hs

def merge (U : Set ℂ) (f g : ℂ → ℂ) (z : ℂ) := if z ∈ U then f z else g z

theorem merge_left (q : Option ℂ) (U : Set ℂ) (f g : ℂ → ℂ) :
    merge U f g =ᶠ[side q U] f :=
  (side_mem q U).mono fun _ hz => ite_eq_left hz

theorem merge_right (he : f =ᶠ[side q (U ∩ D)] g) : merge U f g =ᶠ[side q D] g := by
  rw [EventuallyEq,side,eventually_inf_principal] at he ⊢
  filter_upwards [he] with z hz hd
  exact ite_eq_right_iff.mpr fun hu => hz ⟨hu,hd⟩

theorem merge_diff (hu : IsOpen U) (hd : IsOpen D)
    (hc : ∀ᶠ z in around q, z ∈ U ∪ D) (he : f =ᶠ[side q (U ∩ D)] g)
    (hf : ∀ᶠ z in side q U, DifferentiableAt ℂ f z)
    (hg : ∀ᶠ z in side q D, DifferentiableAt ℂ g z) :
    ∀ᶠ z in around q, DifferentiableAt ℂ (merge U f g) z := by
  rw [EventuallyEq,side,eventually_inf_principal] at he
  rw [side,eventually_inf_principal] at hf hg
  filter_upwards [around_local he,hf,hg,hc] with z hz ha hb h
  rcases h with h|h
  · exact (ha h).congr_of_eventuallyEq ((hu.eventually_mem h).mono fun w hw => ite_eq_left hw)
  apply (hb h).congr_of_eventuallyEq
  filter_upwards [hz,hd.mem_nhds h] with w hw hwd
  exact ite_eq_right_iff.mpr fun hwu => hw ⟨hwu,hwd⟩

theorem merge_tends {L : Filter ℂ} (hc : ∀ᶠ z in around q, z ∈ U ∪ D)
    (he : f =ᶠ[side q (U ∩ D)] g) (hf : Tendsto f (side q U) L) (hg : Tendsto g (side q D) L) :
    Tendsto (merge U f g) (around q) L := by
  rw [← side_sup hc,tendsto_sup]
  exact ⟨hf.congr' (merge_left _ _ _ _).symm,hg.congr' (merge_right he).symm⟩

/-! ## Connected neighbourhoods on the punctured sphere -/

open Metric

theorem around_connected (q : Option ℂ) : ConnectedBasis (around q) := by
  intro T ht
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp ((tendsto_unc q) ht)
  let B := ball (0 : ℂ) ε \ {0}
  have hc : IsPreconnected B :=
    (TauCeti.isConnected_ball_sdiff_singleton (by simp [Complex.rank_real_complex]) (0:ℂ) hε).isPreconnected
  refine ⟨unc q '' B,?_,hc.image _ ?_,image_subset_iff.mpr hsub⟩
  · have hb : B ∈ 𝓝[≠] (0 : ℂ) := inter_mem
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε)) self_mem_nhdsWithin
    filter_upwards [(tendsto_loc q) hb] with z hz
    exact ⟨loc q z,hz,unc_loc _ _⟩
  intro z hz
  apply ContinuousAt.continuousWithinAt
  cases q with
  | none => exact continuousAt_inv₀ hz.2
  | some c => exact continuousAt_id.add_const _

theorem region_local (ho : IsOpen U) {p : ℂ → Prop} (h : ∀ᶠ z in region U, p z) :
    ∀ᶠ z in region U, ∀ᶠ w in 𝓝 z, p w := by
  rw [region,eventually_inf_principal] at h ⊢
  have hc := (eventually_cofinite.mp h).isClosed.isOpen_compl
  filter_upwards [h] with z hz hu
  have hm := hc.mem_nhds (x:=z) (not_not.mpr hz)
  filter_upwards [hm,ho.mem_nhds hu] with w hw hu'
  exact (not_not.mp hw) hu'

theorem region_transfer (ho : IsOpen U) (he : f =ᶠ[region U] g)
    (ha : ∀ᶠ z in region U, AnalyticAt ℂ f z) :
    ∀ᶠ z in region U, DifferentiableAt ℂ g z := by
  filter_upwards [region_local ho he,ha] with z hz h using (h.congr hz).differentiableAt

theorem region_sup (h : ∀ᶠ z in cofinite, z ∈ U ∪ D) : region U ⊔ region D = cofinite := by
  rw [region,region,← inf_sup_left,sup_principal,inf_eq_left]
  exact le_principal_iff.mpr h

/-! ## An ordered system of cuts on the complex sphere -/

open Set
variable {n : ℕ}

/-- The last step joins the last strip back to the first, at infinity. -/
def advance : Fin (n+1) → Fin (n+1) := Fin.snoc (α:=fun _ => Fin (n+1)) Fin.succ 0

@[simp] theorem advance_cast (i : Fin n) : advance i.castSucc = i.succ := Fin.snoc_castSucc _ _ _
@[simp] theorem advance_last (n : ℕ) : advance (Fin.last n) = 0 := Fin.snoc_last _ _

structure Cuts (n : ℕ) where
  q : Fin (n+1) → Option ℂ
  U : Set ℂ
  D : Set ℂ
  strip : Fin (n+1) → Set ℂ
  distinct : Injective q
  infinity : q (Fin.last n) = none
  openU : IsOpen U
  openD : IsOpen D
  plane : ∀ z, z ∈ U ∪ D ↔ some z ∉ range q
  overlap : ∀ z, z ∈ U ∩ D ↔ ∃ i, z ∈ strip i
  conU : ∀ i, ConnectedBasis (side (q i) U)
  conD : ∀ i, ConnectedBasis (side (q i) D)
  left : ∀ i, (side (q i) (strip i)).NeBot
  right : ∀ i, (side (q i) (strip (advance i))).NeBot
  near : ∀ i, ∀ᶠ z in side (q i) (U ∩ D), z ∈ strip i ∨ z ∈ strip (advance i)

namespace Cuts
variable (s : Cuts n)

theorem cofinite : ∀ᶠ z in Filter.cofinite, z ∈ s.U ∪ s.D := by
  rw [eventually_cofinite]
  simp only [s.plane,not_not]
  exact (finite_range s.q).preimage (show Injective (@some ℂ) from Option.some_injective _).injOn

theorem strip_le (i : Fin (n+1)) : s.strip i ⊆ s.U ∩ s.D :=
  fun _ hz => (s.overlap _).mpr ⟨_,hz⟩

theorem neU (i : Fin (n+1)) : (side (s.q i) s.U).NeBot :=
  (s.left i).mono (side_mono _ ((s.strip_le _).trans inter_subset_left))

theorem neD (i : Fin (n+1)) : (side (s.q i) s.D).NeBot :=
  (s.left i).mono (side_mono _ ((s.strip_le _).trans inter_subset_right))

theorem ne_region : (region s.D).NeBot := (s.neD 0).mono (side_region _ _)

end Cuts

variable {J : Type*} [Group J]

def jump (k : Fin (n+1) → J) (i : Fin (n+1)) := (k i)⁻¹ * k (advance i)

theorem telescope (k : Fin (n+1) → J) :
    (List.ofFn fun i : Fin n => (k i.castSucc)⁻¹ * k i.succ).prod = (k 0)⁻¹ * k (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons]
    simp only [Fin.castSucc_zero,Fin.castSucc_succ]
    rw [ih (fun i => k i.succ)]
    simp [← mul_assoc]

theorem jump_prod (k : Fin (n+1) → J) : (List.ofFn (jump k)).prod = 1 := by
  rw [List.ofFn_succ',List.concat_eq_append,List.prod_append,List.prod_singleton]
  simp only [jump,advance_cast,advance_last,telescope]
  group

structure Atlas (n : ℕ) extends Cuts n where
  scU : SimplyConnectedSpace U
  scD : SimplyConnectedSpace D
  openStrip : ∀ i, IsOpen (strip i)
  connectedStrip : ∀ i, IsPreconnected (strip i)
  unique : ∀ {z i j}, z ∈ strip i → z ∈ strip j → i = j

def HasAtlases : Prop :=
  ∀ T : Set ℂ, T.Finite → ∃ (n : ℕ) (s : Atlas n), ∀ z ∈ T, some z ∈ range s.q

end AWC.Sphere
