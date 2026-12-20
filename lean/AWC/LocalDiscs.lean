-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import TauCeti.Topology.Covering.PuncturedDisc
public import TauCeti.Topology.IsLocalHomeomorph.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Degree
public import TauCeti.Topology.Covering.Proper
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

/-! # Each connected component over a punctured disc has a power parametrization -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Set Filter Topology Metric TauCeti

section
open scoped Manifold
local notation "B" => OnePoint ℂ
variable {E : Type} [TopologicalSpace E]

structure Projection (p : E → B) (Ω : Set B) : Prop where
  missing : Ωᶜ.Finite
  land : ∀ x, p x ∈ Ω
  covering : IsCoveringMapOn p Ω
  finite : ∀ y, (p ⁻¹' {y}).Finite

variable {Ω : Set B} {p : E → B}

theorem Projection.localHomeo (h : Projection p Ω) : IsLocalHomeomorph p :=
  fun x => h.covering.isLocalHomeomorphOn x (h.land x)

theorem Projection.cont (h : Projection p Ω) : Continuous p := h.localHomeo.continuous

def Filled (p : E → B) (Ω : Set B) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y) (_ : IsManifold 𝓘(ℂ) 1 Y)
    (_ : T2Space Y) (_ : CompactSpace Y) (_ : ConnectedSpace Y)
    (b : RiemannSurface.FiniteHolomorphicMap Y B) (i : E → Y), IsOpenEmbedding i ∧ DenseRange i ∧
      (range i)ᶜ.Finite ∧ (∀ x, b (i x) = p x) ∧ ∀ y, b y ∈ Ω → y ∈ range i

def Filling : Prop :=
  ∀ {E : Type} [TopologicalSpace E] [T2Space E] [ConnectedSpace E]
    {p : E → B} {Ω : Set B}, Projection p Ω → Filled p Ω

end

section
section
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})
variable {E : Type} [TopologicalSpace E] {f : E → 𝔻*}

theorem component_power (hf : IsCoveringMap f) (hfin : ∀ w, (f ⁻¹' {w}).Finite)
    (j : ConnectedComponents E) :
    ∃ (e : ℕ) (he : e ≠ 0) (φ : 𝔻* → E), IsOpenEmbedding φ ∧
      (∀ w, f (φ w) = puncturedDiscPow he w) ∧
      ∀ x, x ∈ range φ ↔ ConnectedComponents.mk x = j := by
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe j
  let A := {y ∈ connectedComponent x | f y = f x}
  have hfA : A.Finite := (hfin (f x)).subset fun _ hy => hy.2
  have he := ((Set.ncard_pos hfA).mpr ⟨x,mem_connectedComponent,rfl⟩).ne'
  obtain ⟨h,hh⟩ := (hf.exists_homeomorph_connectedComponent_puncturedDiscPow_comp_eq_iff
    hfin x he (f x)).mpr rfl
  have : LocallyPathConnectedSpace 𝔻* := (isOpen_ball.sdiff isClosed_singleton).locallyPathConnectedSpace
  have := hf.isLocalHomeomorph.locallyPathConnectedSpace
  refine ⟨_,he,Subtype.val ∘ h.symm,
    isOpen_connectedComponent.isOpenEmbedding_subtypeVal.comp h.symm.isOpenEmbedding,?_,?_⟩
  · intro w
    have ht := congrFun hh (h.symm w)
    rw [comp_apply,h.apply_symm_apply] at ht
    exact ht.symm
  · intro y
    rw [range_comp,h.symm.surjective.range_eq,image_univ,Subtype.range_val,
      ← connectedComponents_preimage_singleton]
    rfl

theorem components_finite (hf : IsCoveringMap f) (hfin : ∀ w, (f ⁻¹' {w}).Finite) :
    Finite (ConnectedComponents E) := by
  let w := puncturedDiscBasepoint
  let _ := (hfin w).to_subtype
  apply Finite.of_surjective (fun x : f ⁻¹' {w} => ConnectedComponents.mk x.val)
  intro j
  obtain ⟨e,he,φ,_,hp,hr⟩ := component_power hf hfin j
  obtain ⟨⟨u,hu⟩⟩ := (Nat.card_ne_zero.mp ((card_puncturedDiscPow_preimage_singleton he w).trans_ne he)).1
  exact ⟨⟨φ u,(hp u).trans hu⟩,(hr _).mp (mem_range_self _)⟩

end

/-! ## A holomorphic disc around one omitted value avoiding all others -/

section
open scoped Manifold ContDiff
local notation "B" => OnePoint ℂ
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})
variable {E : Type} [TopologicalSpace E] {p : E → B} {Ω : Set B} {z : B}

structure Window (Ω : Set B) (z : B) where
  f : ℂ → B
  zero : f 0 = z
  emb : IsOpenEmbedding f
  smooth : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f
  inside : ∀ w : 𝔻*, f w ∈ Ω

theorem sphere_param (z : B) : ∃ f : ℂ → B, f 0 = z ∧ IsOpenEmbedding f ∧
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f := by
  induction z using OnePoint.rec with
  | infty =>
    exact ⟨OnePoint.invChart.symm,OnePoint.invChart_symm_zero,
      OnePoint.invChart.symm.isOpenEmbedding (by simp),OnePoint.contMDiff_invChart_symm⟩
  | coe z =>
    exact ⟨fun w => ((z+w : ℂ) : B),by simp,
      OnePoint.isOpenEmbedding_coe.comp (Homeomorph.addLeft z).isOpenEmbedding,
      OnePoint.contMDiff_coe.comp (contDiff_const.add contDiff_id).contMDiff⟩

theorem window_exists (h : Ωᶜ.Finite) (z : B) : Nonempty (Window Ω z) := by
  obtain ⟨f,hf,he,hs⟩ := sphere_param z
  have hn : f ⁻¹' (Ωᶜ \ {z})ᶜ ∈ 𝓝 (0 : ℂ) :=
    (h.sdiff.isClosed.isOpen_compl.preimage he.continuous).mem_nhds (by simp [hf])
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hn
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨⟨fun w => f (r*w),by simpa using hf,
    he.comp (Homeomorph.mulLeft₀ _ hr0).isOpenEmbedding,
    hs.comp (contDiff_const.mul contDiff_id).contMDiff,?_⟩⟩
  intro w
  have hw : ‖(w : ℂ)‖ < 1 := by simpa [mem_ball] using w.property.1
  have h' : (r : ℂ) * w.val ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    simpa using mul_lt_mul_of_pos_left hw hr
  by_contra hout
  exact hr' h' ⟨hout,fun hz => w.property.2 (eq_zero_of_ne_zero_of_mul_left_eq_zero hr0
    (he.injective ((show f (r*w.val) = z from hz).trans hf.symm)))⟩

namespace Window
variable (d : Window Ω z)

def punctured (w : 𝔻*) := d.f w

theorem embedding : IsOpenEmbedding d.punctured :=
  d.emb.comp (isOpen_ball.sdiff isClosed_singleton).isOpenEmbedding_subtypeVal

theorem subset : range d.punctured ⊆ Ω := range_subset_iff.mpr d.inside

end Window

end

/-! ## Parametrizing all the ends over one omitted point -/

open scoped Manifold ContDiff
local notation "B" => OnePoint ℂ
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})
variable {E : Type} [TopologicalSpace E] {p : E → B} {Ω : Set B} {z : B}

structure Ends (p : E → B) (Ω : Set B) (z : B) extends Window Ω z where
  J : Type
  [fin : Finite J]
  e : J → ℕ
  pos : ∀ j, e j ≠ 0
  φ : J → 𝔻* → E
  openEmb : ∀ j, IsOpenEmbedding (φ j)
  power : ∀ j w, p (φ j w) = f (w.val ^ e j)
  separate : Pairwise fun j k => Disjoint (range (φ j)) (range (φ k))
  cover : ∀ x, p x ∈ range toWindow.punctured → ∃ j, x ∈ range (φ j)

attribute [instance] Ends.fin

theorem ends_exist (hp : Projection p Ω) (z : B) : Nonempty (Ends p Ω z) := by
  obtain ⟨d⟩ := window_exists hp.missing z
  let R := range d.punctured
  let h := d.embedding.isEmbedding.toHomeomorph
  let f : (p ⁻¹' R) → 𝔻* := h.symm ∘ R.restrictPreimage p
  have hf : IsCoveringMap f :=
    (hp.covering.mono d.subset).isCoveringMap_restrictPreimage.homeomorph_comp h.symm
  have hu (x : p ⁻¹' R) : p x = d.punctured (f x) :=
    congrArg Subtype.val (h.apply_symm_apply (R.restrictPreimage p x)).symm
  have hfin (w) : (f ⁻¹' {w}).Finite :=
    ((hp.finite (d.punctured w)).preimage Subtype.val_injective.injOn).subset
      fun x hx => (hu x).trans (congrArg d.punctured hx)
  choose e he φ hφ hpow hr using component_power hf hfin
  refine ⟨{ toWindow := d
            J := ConnectedComponents (p ⁻¹' R)
            fin := components_finite hf hfin
            e := e
            pos := he
            φ := fun j => Subtype.val ∘ φ j
            openEmb := fun j =>
              (d.embedding.isOpen_range.preimage hp.cont).isOpenEmbedding_subtypeVal.comp (hφ j)
            power := fun j w => (hu _).trans ((congrArg d.punctured (hpow j w)).trans
              (congrArg d.f (coe_puncturedDiscPow_apply _ _)))
            separate := ?_
            cover := ?_ }⟩
  · intro j k hjk
    apply disjoint_left.mpr
    rintro _ ⟨u,rfl⟩ ⟨v,heq⟩
    have h' : φ k v = φ j u := Subtype.ext heq
    exact hjk (((hr j _).mp (mem_range_self _)).symm.trans ((hr k _).mp ⟨v,h'⟩))
  · intro x hx
    let y : p ⁻¹' R := ⟨x,hx⟩
    obtain ⟨u,hu'⟩ := (hr (ConnectedComponents.mk y) y).mpr rfl
    exact ⟨_,u,congrArg Subtype.val hu'⟩

end

/-! ## The portions near the added points exhaust the ends -/

open scoped Manifold ContDiff
local notation "B" => OnePoint ℂ
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})
variable {E : Type} [TopologicalSpace E] {p : E → B} {Ω : Set B} {z : B}

theorem Projection.compact_preimage (hp : Projection p Ω)
    {K : Set B} (hk : IsCompact K) (hl : K ⊆ Ω) : IsCompact (p ⁻¹' K) := by
  have h := (hp.covering.mono hl).isCoveringMap_restrictPreimage
  have hfin (y : K) : Finite (K.restrictPreimage p ⁻¹' {y}) := by
    apply finite_coe_iff.mp
    exact ((hp.finite y.val).preimage Subtype.val_injective.injOn).subset fun x hx =>
      congrArg Subtype.val (show K.restrictPreimage p x = y from hx)
  let _ := isCompact_iff_compactSpace.mp hk
  apply isCompact_iff_compactSpace.mpr
  rw [← isCompact_univ_iff]
  simpa using (h.isProperMap hfin).isCompact_preimage isCompact_univ

theorem Ends.exhaust (d : Ends p Ω z) (hp : Projection p Ω) (hz : z ∉ Ω)
    {r : ℝ} (hr : 0 < r) : ∀ᶠ y in 𝓝 z,
      ∀ x, p x = y → ∃ (j : d.J) (u : 𝔻*), ‖u.val‖ < r ∧ d.φ j u = x := by
  have hn : ∀ᶠ w : ℂ in 𝓝 0, ∀ j : d.J, ‖w‖ < r ^ d.e j := by
    apply eventually_all.mpr
    intro j
    simpa only [mem_ball_zero_iff] using
      (eventually_mem_set.mpr (ball_mem_nhds (0 : ℂ) (pow_pos hr (d.e j))))
  have hzero : 𝓝 z = map d.f (𝓝 0) := by rw [d.emb.map_nhds_eq,d.zero]
  rw [hzero]
  apply eventually_map.mpr
  filter_upwards [hn,ball_mem_nhds (0 : ℂ) one_pos] with w hw hw' x he
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hz ((he.trans d.zero) ▸ hp.land x)
  obtain ⟨j,u,rfl⟩ := d.cover x ⟨⟨w,hw',hw0⟩,he.symm⟩
  have hue := d.emb.injective ((d.power j u).symm.trans he)
  refine ⟨j,u,?_,rfl⟩
  have hnorm := hw j
  rw [← hue,norm_pow] at hnorm
  exact lt_of_not_ge fun h => hnorm.not_ge (pow_le_pow_left₀ hr.le h _)

end AWC.Surface
