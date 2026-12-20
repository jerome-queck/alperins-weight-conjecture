-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.SphereGenerators
public import AWC.LocalDiscs

/-! # Gluing a cover with deck transformations -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Set Filter Topology AWC.Sphere
open scoped Classical
variable {n : ℕ} {H : Type} [Group H]

section
local notation "B" => OnePoint ℂ
variable {E : Type} [TopologicalSpace E]

structure Deck (p : E → B) (H : Type) [Group H] where
  d : H → E → E
  smooth : ∀ h, Continuous (d h)
  one : ∀ x, d 1 x = x
  mul : ∀ g h x, d (g*h) x = d h (d g x)
  over : ∀ h x, p (d h x) = p x
  free : ∀ x, Injective (fun g => d g x)

def RegularCover (Ω : Set B) (H : Type) [Group H] : Prop :=
  ∃ (E : Type) (_ : TopologicalSpace E) (_ : T2Space E) (_ : ConnectedSpace E)
    (p : E → B), Projection p Ω ∧ Nonempty (Deck p H) ∧
      ∀ y ∈ Ω, Nat.card (p ⁻¹' {y}) = Nat.card H

end

/-! ## A bundle of sheets glued across the strips by left multiplication -/

section
local notation "B" => OnePoint ℂ
namespace Gluing
variable (s : Atlas n) (k : Fin (n+1) → H)
abbrev Domain := ↥(s.U ∪ s.D)
local notation "Ω₀" => Domain s

def patch : Bool → Set Ω₀
  | false => Subtype.val ⁻¹' s.U
  | true => Subtype.val ⁻¹' s.D

theorem open_patch (a : Bool) : IsOpen (patch s a) := by
  cases a
  · exact s.openU.preimage continuous_subtypeVal
  · exact s.openD.preimage continuous_subtypeVal

def idx (x : Ω₀) : Bool := if x.val ∈ s.U then false else true

theorem idx_mem (x : Ω₀) : x ∈ patch s (idx s x) := by
  unfold idx
  split
  · assumption
  · rename_i h
    exact (mem_union _ _ _ |>.mp x.property).resolve_left h

def level (x : Ω₀) : Fin (n+1) :=
  if h : x.val ∈ s.U ∩ s.D then ((s.overlap _).mp h).choose else 0

theorem level_eq {j : Fin (n+1)} {x : Ω₀} (hx : x.val ∈ s.strip j) : level s x = j := by
  rw [level,dite_eq_left (s.strip_le _ hx)]
  exact s.unique (((s.overlap _).mp (s.strip_le _ hx)).choose_spec) hx

theorem level_local {x : Ω₀} (hx : x.val ∈ s.U ∩ s.D) :
    ∀ᶠ y in 𝓝 x, level s y = level s x := by
  obtain ⟨i,hi⟩ := (s.overlap _).mp hx
  filter_upwards [((s.openStrip i).preimage continuous_subtypeVal).mem_nhds hi] with y hy
  exact (level_eq s hy).trans (level_eq s hi).symm

def label (a : Bool) (x : Ω₀) : H := if a then k (level s x) else 1

def change (a b : Bool) (x : Ω₀) (h : H) : H :=
  (label s k b x)⁻¹ * (label s k a x * h)

theorem change_cont [TopologicalSpace H] [DiscreteTopology H] (a b : Bool) :
    ContinuousOn (fun p : Ω₀ × H => change s k a b p.1 p.2)
      ((patch s a ∩ patch s b) ×ˢ univ) := by
  rintro ⟨x,g⟩ ⟨hx,_⟩
  apply ContinuousAt.continuousWithinAt
  by_cases he : a = b
  · subst b
    simp only [change,inv_mul_cancel_left]
    exact continuous_snd.continuousAt
  have ht : x.val ∈ s.U ∩ s.D := by
    cases a <;> cases b <;> first | exact (he rfl).elim | exact hx | exact ⟨hx.2,hx.1⟩
  have h : Continuous (fun p : Ω₀ × H => change s k a b x p.2) :=
    (continuous_of_discreteTopology (f:=change s k a b x)).comp continuous_snd
  apply h.continuousAt.congr
  filter_upwards [continuous_fst.continuousAt.eventually (level_local s ht)] with y hy
  simp [change,label,hy]

def bundle [TopologicalSpace H] [DiscreteTopology H] : FiberBundleCore Bool Ω₀ H where
  baseSet := patch s
  isOpen_baseSet := open_patch s
  indexAt := idx s
  mem_baseSet_at := idx_mem s
  coordChange := change s k
  coordChange_self _ _ _ _ := inv_mul_cancel_left _ _
  continuousOn_coordChange := change_cont s k
  coordChange_comp _ _ _ _ _ _ := by simp [change]

end Gluing

end

/-! ## The glued space covers the complement of finitely many points -/

section
section
local notation "B" => OnePoint ℂ
namespace Gluing
variable (s : Atlas n) (k : Fin (n+1) → H)
local notation "Ω₀" => Domain s
variable [TopologicalSpace H] [DiscreteTopology H]
local notation "Y" => FiberBundleCore.TotalSpace (bundle s k)

def base (x : Ω₀) : B := x.val

theorem emb : IsOpenEmbedding (base s) :=
  OnePoint.isOpenEmbedding_coe.comp (s.openU.union s.openD).isOpenEmbedding_subtypeVal

theorem missing : (range (base s))ᶜ.Finite := by
  have hf : {x | x ∉ s.U ∪ s.D}.Finite := eventually_cofinite.mp s.cofinite
  apply ((hf.image (OnePoint.some : ℂ → B)).insert (OnePoint.infty : B)).subset
  intro x hx
  induction x using OnePoint.rec with
  | infty => exact mem_insert _ _
  | coe z =>
    by_cases h : z ∈ s.U ∪ s.D
    · exact (hx ⟨⟨z,h⟩,rfl⟩).elim
    · exact mem_insert_of_mem _ ⟨z,h,rfl⟩

def project : Y → B := base s ∘ (bundle s k).proj

theorem even (x : Ω₀) : IsEvenlyCovered (project s k) (base s x) H := by
  have h : IsEvenlyCovered (bundle s k).proj x H :=
    .of_trivialization (t:=(bundle s k).localTrivAt x) ((bundle s k).mem_localTrivAt_baseSet x)
  exact (h.homeomorph_comp (emb s).isEmbedding.toHomeomorph).subtypeVal_comp _
    (emb s).isOpen_range

theorem proj [Finite H] : Projection (project s k) (range (base s)) where
  missing := missing s
  land x := ⟨x.1,rfl⟩
  covering := by
    rintro _ ⟨x,rfl⟩
    exact (even s k x).to_isEvenlyCovered_preimage
  finite y := by
    by_cases h : y ∈ range (base s)
    · obtain ⟨x,rfl⟩ := h
      exact Set.finite_coe_iff.mp (Finite.of_equiv H (even s k x).fiberHomeomorph.toEquiv)
    · exact (finite_empty.subset fun x hx => (h ⟨x.1,hx⟩).elim)

theorem hausdorff : T2Space Y := by
  have h : IsCoveringMap (bundle s k).proj := IsFiberBundle.isCoveringMap (F:=H)
    fun x => ⟨(bundle s k).localTrivAt x,(bundle s k).mem_localTrivAt_baseSet x⟩
  constructor
  intro x y hne
  by_cases he : (bundle s k).proj x = (bundle s k).proj y
  · exact h.isSeparatedMap x y he hne
  obtain ⟨u,v,hu,hv,hx,hy,hd⟩ := t2_separation he
  exact ⟨_,_,hu.preimage h.continuous,hv.preimage h.continuous,hx,hy,hd.preimage _⟩

end Gluing

end

/-! ## A free right action commutes with all the gluing maps -/

local notation "B" => OnePoint ℂ
namespace Gluing
variable (s : Atlas n) (k : Fin (n+1) → H)
local notation "Ω₀" => Domain s
variable [TopologicalSpace H] [DiscreteTopology H]
local notation "Y" => FiberBundleCore.TotalSpace (bundle s k)

def coord (x : Y) : H := x.2

def act (g : H) (x : Y) : Y := ⟨x.1,coord s k x * g⟩

theorem chart_act (a : Bool) (g : H) :
    ((bundle s k).localTriv a) ∘ act s k g =
    (fun p : Ω₀ × H => (p.1,p.2 * g)) ∘ ((bundle s k).localTriv a) := by
  funext x
  change (x.1,change s k (idx s x.1) a x.1 (coord s k x * g)) =
    (x.1,change s k (idx s x.1) a x.1 (coord s k x) * g)
  simp only [change,mul_assoc]

theorem act_cont (g : H) : Continuous (act s k g) := by
  rw [continuous_iff_continuousAt]
  intro x
  let a := idx s x.1
  let e := ((bundle s k).localTriv a).toOpenPartialHomeomorph
  have hx : x ∈ e.source := idx_mem s _
  have he : act s k g ⁻¹' e.source ∈ 𝓝 x := e.open_source.mem_nhds hx
  apply (e.continuousAt_iff_continuousAt_comp_left he).mpr
  change ContinuousAt (⇑((bundle s k).localTriv a) ∘ act s k g) x
  rw [chart_act]
  have hc : Continuous (fun p : Ω₀ × H => (p.1,p.2 * g)) :=
    continuous_fst.prodMk ((continuous_of_discreteTopology (f:=fun h : H => h*g)).comp continuous_snd)
  exact hc.continuousAt.comp (e.continuousAt hx)

def deck : Deck (project s k) H where
  d := act s k
  smooth := act_cont s k
  one x := by
    unfold act
    rw [mul_one]
    rfl
  mul g h x := by
    change (⟨x.1,coord s k x * (g*h)⟩ : Y) = ⟨x.1,coord s k x * g * h⟩
    rw [mul_assoc]
  over _ _ := rfl
  free x := by
    intro g h he
    exact mul_left_cancel (a:=coord s k x) (congrArg (coord s k) he)

end Gluing

end

/-! ## Constancy of clopen membership on sheets and transport across strips -/

local notation "B" => OnePoint ℂ
namespace Gluing
variable (s : Atlas n) (k : Fin (n+1) → H)
local notation "Ω₀" => Domain s
variable [TopologicalSpace H] [DiscreteTopology H]
local notation "Y" => FiberBundleCore.TotalSpace (bundle s k)

theorem patch_connected (a : Bool) : IsPreconnected (patch s a) := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  cases a
  · rw [patch,image_preimage_eq_of_subset (by rw [Subtype.range_val]; exact subset_union_left)]
    let _ := s.scU
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
  · rw [patch,image_preimage_eq_of_subset (by rw [Subtype.range_val]; exact subset_union_right)]
    let _ := s.scD
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance

def slice (a : Bool) (h : H) (x : Ω₀) : Y :=
  (bundle s k).localTriv a |>.toOpenPartialHomeomorph.symm (x,h)

theorem slice_cont (a : Bool) (h : H) :
    ContinuousOn (slice s k a h) (patch s a) :=
  ((bundle s k).localTriv a).toOpenPartialHomeomorph.symm.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hx => ((bundle s k).mem_localTriv_target _ _).mpr hx)

theorem strip_point (j : Fin (n+1)) : ∃ x : Ω₀, x.val ∈ s.strip j := by
  have := s.left j
  obtain ⟨z,hz⟩ := (side_mem (s.q j) (s.strip j)).exists
  exact ⟨⟨z,Or.inl (s.strip_le j hz).1⟩,hz⟩

theorem match_slice (h : H) {j : Fin (n+1)} {x : Ω₀} (hx : x.val ∈ s.strip j) :
    slice s k false (k j * h) x = slice s k true h x := by
  change (⟨x,change (H:=H) s k false (idx s x) x (k j * h)⟩ : Y) =
    ⟨x,change (H:=H) s k true (idx s x) x h⟩
  simp only [change,label,level_eq s hx]
  simp

def contains (V : Set Y) (a : Bool) (h : H) : Prop :=
  slice s k a h '' patch s a ⊆ V

theorem contains_iff {V : Set Y} (hV : IsClopen V) (a : Bool) (h : H) {x : Ω₀}
    (hx : x ∈ patch s a) : contains s k V a h ↔ slice s k a h x ∈ V :=
  ⟨fun w => w (mem_image_of_mem _ hx),fun w =>
    ((patch_connected s a).image _ (slice_cont s k a h)).subset_isClopen hV
      ⟨_,mem_image_of_mem _ hx,w⟩⟩

theorem transport {V : Set Y} (hV : IsClopen V) (j : Fin (n+1)) (h : H) :
    contains s k V false (k j * h) ↔ contains s k V true h := by
  obtain ⟨x,hx⟩ := strip_point s j
  have hh := s.strip_le j hx
  rw [contains_iff s k hV false _ (x:=x) hh.1,contains_iff s k hV true _ (x:=x) hh.2,
    match_slice s k h hx]

end Gluing

end AWC.Surface
