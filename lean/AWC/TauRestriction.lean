/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file licenses/TauCeti-LICENSE.
Authors: The Tau Ceti contributors

Adapted in AWC.Bergman. Constructed restriction directly using domination of measures.
Source at d91980bdc255e6e50506be147ad9bcb88eb9fcc0
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Complex/HolomorphicFunctions/Bergman/Restriction.lean
-/
module

public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.Basic
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bounded
import TauCeti.Analysis.Normed.Operator.Compact.Pi

/-!
# Compact restriction from Bergman spaces

Restriction from the native `L²` Bergman space to bounded holomorphic functions on a
relatively compact open set is continuous. For finite-dimensional values it is compact:
factor through an intermediate relatively compact open set and use native Montel compactness
for bounded holomorphic functions.

These are actual analytic bonding maps, rather than compactness assumptions on an abstract
cochain space. Finite-dimensional sheaf cohomology additionally needs the Čech comparison,
lifting and iteration arguments.

The componentwise restrictions `AWC.Bergman.restrictPi` and
`AWC.Bergman.restrictPi₂` of singly and doubly indexed families of Bergman classes, as
used for Čech cochains, are compact for finite
families shrunk relatively compactly with proper values.
-/

public noncomputable section

open MeasureTheory Metric Set TopologicalSpace BoundedContinuousFunction
open scoped ENNReal

open TauCeti TauCeti.BergmanSpace

namespace AWC.Bergman

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
variable {U V W : Opens ℂ}

private def restrictBoundedAux (hV : IsCompact (closure (V : Set ℂ)))
    (hVU : closure (V : Set ℂ) ⊆ U) (u : bergmanSpace F U) :
    boundedHolomorphicFunctions F V :=
  BoundedHolomorphicFunctions.of V (representative u)
    ((differentiableOn_representative u).mono (subset_closure.trans hVU))
    (hV.image_of_continuousOn ((differentiableOn_representative u).continuousOn.mono hVU)
      |>.isBounded.exists_norm_le.choose)
    fun x hx ↦ hV.image_of_continuousOn
      ((differentiableOn_representative u).continuousOn.mono hVU)
      |>.isBounded.exists_norm_le.choose_spec _ ⟨x, subset_closure hx, rfl⟩

omit [CompleteSpace F] in
private theorem restrictBoundedAux_apply (hV : IsCompact (closure (V : Set ℂ)))
    (hVU : closure (V : Set ℂ) ⊆ U) (u : bergmanSpace F U) (x : V) :
    (restrictBoundedAux hV hVU u : V →ᵇ F) x = representative u x := by
  simp [restrictBoundedAux]

/-- Restrict a native Bergman class to bounded holomorphic functions on a relatively compact
open subset. The value is the unique holomorphic representative, independent of choices. -/
def restrictBounded (hV : IsCompact (closure (V : Set ℂ)))
    (hVU : closure (V : Set ℂ) ⊆ U) :
    bergmanSpace F U →L[ℂ] boundedHolomorphicFunctions F V := by
  let T : bergmanSpace F U →ₗ[ℂ] boundedHolomorphicFunctions F V :=
    { toFun := restrictBoundedAux hV hVU
      map_add' := fun u v ↦ Subtype.ext (BoundedContinuousFunction.ext fun x ↦ by
        simpa [restrictBoundedAux_apply] using
          representative_add u v (hVU (subset_closure x.property)))
      map_smul' := fun c u ↦ Subtype.ext (BoundedContinuousFunction.ext fun x ↦ by
        simpa [restrictBoundedAux_apply] using
          representative_smul c u (hVU (subset_closure x.property))) }
  let C := (exists_norm_representative_le (F := F) hV hVU).choose
  have hC := (exists_norm_representative_le (F := F) hV hVU).choose_spec
  refine T.mkContinuous C fun u ↦ (BoundedContinuousFunction.norm_le
    (mul_nonneg hC.1 (norm_nonneg u))).2 fun x ↦ ?_
  simpa [T, restrictBoundedAux_apply] using hC.2 u x (subset_closure x.property)

@[simp]
theorem restrictBounded_apply (hV : IsCompact (closure (V : Set ℂ)))
    (hVU : closure (V : Set ℂ) ⊆ U) (u : bergmanSpace F U) (x : V) :
    (restrictBounded hV hVU u : V →ᵇ F) x = representative u x := by
  simp [restrictBounded, restrictBoundedAux_apply]

/-- Restriction through a further bounded-holomorphic stage agrees with direct restriction. -/
theorem restrict_comp_restrictBounded (hW : IsCompact (closure (W : Set ℂ)))
    (hWU : closure (W : Set ℂ) ⊆ U) (hV : IsCompact (closure (V : Set ℂ)))
    (hVW : closure (V : Set ℂ) ⊆ W) :
    (BoundedHolomorphicFunctions.restrict (subset_closure.trans hVW)).comp
      (restrictBounded (F := F) hW hWU) =
        restrictBounded hV (hVW.trans (subset_closure.trans hWU)) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  exact (BoundedHolomorphicFunctions.restrict_apply (subset_closure.trans hVW)
    (restrictBounded hW hWU u) x).trans ((restrictBounded_apply hW hWU u _).trans
      (restrictBounded_apply hV _ u x).symm)

/-- For proper (in particular, finite-dimensional) values, Bergman restriction to a
relatively compact open set is compact. -/
theorem isCompactOperator_restrictBounded [ProperSpace F]
    (hV : IsCompact (closure (V : Set ℂ))) (hVU : closure (V : Set ℂ) ⊆ U) :
    IsCompactOperator (restrictBounded (F := F) hV hVU) := by
  obtain ⟨r, hr, hrU⟩ := hV.exists_cthickening_subset_open U.isOpen hVU
  let W : Opens ℂ := ⟨thickening r (closure (V : Set ℂ)), isOpen_thickening⟩
  have hW : IsCompact (closure (W : Set ℂ)) :=
    hV.cthickening.of_isClosed_subset isClosed_closure (closure_thickening_subset_cthickening _ _)
  have hWU : closure (W : Set ℂ) ⊆ U :=
    (closure_thickening_subset_cthickening _ _).trans hrU
  have hVW : closure (V : Set ℂ) ⊆ W := self_subset_thickening hr _
  have hcompact := BoundedHolomorphicFunctions.isCompactOperator_restrict_of_isCompact_closure
    (E := F) hV hVW
  have heq := restrict_comp_restrictBounded (F := F) hW hWU hV hVW
  rw [← heq]
  exact hcompact.comp_clm (restrictBounded hW hWU)

section Inclusion

omit [CompleteSpace F]

/-- On a finite-measure open set, bounded holomorphic functions define native Bergman classes. -/
def ofBounded [IsFiniteMeasure (volume.restrict (V : Set ℂ))] :
    boundedHolomorphicFunctions F V →L[ℂ] bergmanSpace F V := by
  let T : boundedHolomorphicFunctions F V →ₗ[ℂ] bergmanSpace F V :=
    { toFun := fun f ↦ ⟨(BoundedHolomorphicFunctions.memLp_extend (μ := volume) 2 f).toLp _,
        (mem_bergmanSpace_iff F V).2 ⟨
        BoundedHolomorphicFunctions.extend f,
        BoundedHolomorphicFunctions.differentiableOn_extend f, MemLp.coeFn_toLp _⟩⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        simp only [Submodule.coe_add]
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with x hx
        exact (BoundedHolomorphicFunctions.extend_apply (f + g) ⟨x, hx⟩).trans
          (by simp [← BoundedHolomorphicFunctions.extend_apply f ⟨x, hx⟩,
            ← BoundedHolomorphicFunctions.extend_apply g ⟨x, hx⟩])
      map_smul' := by
        intro c f
        apply Subtype.ext
        simp only [Submodule.coe_smul]
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with x hx
        exact (BoundedHolomorphicFunctions.extend_apply (c • f) ⟨x, hx⟩).trans
          (by simp [← BoundedHolomorphicFunctions.extend_apply f ⟨x, hx⟩]) }
  refine T.mkContinuous ((measureUnivNNReal (volume.restrict (V : Set ℂ))) ^
    (2 : ℝ≥0∞).toReal⁻¹) fun f ↦ ?_
  -- Expose the native `L²` class constructed by the linear map before applying its norm bound.
  change ‖(BoundedHolomorphicFunctions.memLp_extend (μ := volume) 2 f).toLp _‖ ≤ _
  exact Lp.norm_le_of_ae_bound (norm_nonneg f)
    ((MemLp.coeFn_toLp
      (BoundedHolomorphicFunctions.memLp_extend (μ := volume) 2 f)).mono fun x hx ↦ by
      rw [hx]
      exact BoundedHolomorphicFunctions.norm_extend_apply_le f x)

/-- The inclusion into Bergman space preserves the holomorphic representative almost everywhere. -/
theorem coeFn_ofBounded [IsFiniteMeasure (volume.restrict (V : Set ℂ))]
    (f : boundedHolomorphicFunctions F V) :
    (ofBounded f : Lp F 2 (volume.restrict (V : Set ℂ))) =ᵐ[volume.restrict (V : Set ℂ)]
      BoundedHolomorphicFunctions.extend f := by
  simp only [ofBounded, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp (BoundedHolomorphicFunctions.memLp_extend (μ := volume) 2 f)


/- Passing to the smaller measure preserves the representative almost everywhere.
This gives the map directly, without transporting along a measure equality. -/
private def restrictLinear (hVU : V ≤ U) : bergmanSpace F U →ₗ[ℂ] bergmanSpace F V := by
  have hμ := Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hVU)
  refine
    { toFun := fun u ↦ ⟨((Lp.memLp u.val).mono_measure hμ).toLp u.val,
        (mem_bergmanSpace_iff F V).mpr ⟨representative u,
          (differentiableOn_representative u).mono (SetLike.coe_subset_coe.mpr hVU),
          (MemLp.coeFn_toLp _).trans ((coeFn_ae_eq_representative u).filter_mono (ae_mono hμ))⟩⟩
      map_add' := ?_
      map_smul' := ?_ }
  · intro u v
    apply Subtype.ext
    simp only [Submodule.coe_add]
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact (Lp.coeFn_add u.val v.val).filter_mono (ae_mono hμ)
  · intro c u
    apply Subtype.ext
    simp only [Submodule.coe_smul]
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact (Lp.coeFn_smul c u.val).filter_mono (ae_mono hμ)

private theorem restrictLinear_ae (hVU : V ≤ U) (u : bergmanSpace F U) :
    (restrictLinear hVU u : Lp F 2 (volume.restrict (V : Set ℂ))) =ᵐ[volume.restrict (V : Set ℂ)]
      (u : Lp F 2 (volume.restrict (U : Set ℂ))) :=
  MemLp.coeFn_toLp ((Lp.memLp u.val).mono_measure
    (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hVU)))

private theorem norm_restrictLinear_le (hVU : V ≤ U) (u : bergmanSpace F U) :
    ‖restrictLinear hVU u‖ ≤ ‖u‖ := by
  rw [← Submodule.norm_coe (restrictLinear hVU u), ← Submodule.norm_coe u,
    Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (restrictLinear_ae hVU u)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _
    (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hVU)))

/-- Restriction of native Bergman classes along any inclusion of open sets. It is the native
`L²` restriction, and does not require compactness, finite measure or complete values. -/
def restrict (hVU : V ≤ U) : bergmanSpace F U →L[ℂ] bergmanSpace F V :=
  (restrictLinear hVU).mkContinuous 1 fun u ↦ by
    rw [one_mul]
    exact norm_restrictLinear_le hVU u

/-- Restriction preserves the original `L²` representative on the smaller open set. -/
theorem coeFn_restrict (hVU : V ≤ U) (u : bergmanSpace F U) :
    (restrict hVU u : Lp F 2 (volume.restrict (V : Set ℂ))) =ᵐ[volume.restrict (V : Set ℂ)]
      (u : Lp F 2 (volume.restrict (U : Set ℂ))) :=
  restrictLinear_ae hVU u

/-- Restriction does not increase the actual Bergman `L²` norm. -/
theorem norm_restrict_apply_le (hVU : V ≤ U) (u : bergmanSpace F U) :
    ‖restrict hVU u‖ ≤ ‖u‖ :=
  norm_restrictLinear_le hVU u

/-- Bergman restriction is a contraction. -/
theorem norm_restrict_le (hVU : V ≤ U) : ‖restrict (F := F) hVU‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa only [one_mul] using norm_restrict_apply_le hVU u

/-- The holomorphic representative of a restriction agrees on its open set with the original
representative. Thus restriction is independent of every representative choice. -/
@[simp]
theorem representative_restrict (hVU : V ≤ U) (u : bergmanSpace F U) {x : ℂ} (hx : x ∈ V) :
    representative (restrict hVU u) x = representative u x :=
  eqOn_representative ((differentiableOn_representative u).mono (SetLike.coe_subset_coe.mpr hVU))
    ((coeFn_restrict hVU u).trans ((coeFn_ae_eq_representative u).filter_mono
      (ae_mono (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hVU))))) hx

@[simp]
theorem representative_ofBounded [IsFiniteMeasure (volume.restrict (V : Set ℂ))]
    (f : boundedHolomorphicFunctions F V) {x : ℂ} (hx : x ∈ V) :
    representative (ofBounded f) x = BoundedHolomorphicFunctions.extend f x :=
  eqOn_representative (BoundedHolomorphicFunctions.differentiableOn_extend f)
    (coeFn_ofBounded f) hx

end Inclusion

/-- Relatively compact Bergman restriction factors through the native bounded-holomorphic
stage, identifying the analytic bonding map used in the compactness argument. -/
theorem ofBounded_comp_restrictBounded (hV : IsCompact (closure (V : Set ℂ)))
    (hVU : closure (V : Set ℂ) ⊆ U)
    [IsFiniteMeasure (volume.restrict (V : Set ℂ))] :
    (ofBounded (F := F) (V := V)).comp (restrictBounded hV hVU) =
      restrict (SetLike.coe_subset_coe.mp (subset_closure.trans hVU)) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  apply Lp.ext
  simp only [ContinuousLinearMap.comp_apply]
  filter_upwards [coeFn_ofBounded (restrictBounded hV hVU u),
    coeFn_ae_eq_representative (restrict (SetLike.coe_subset_coe.mp (subset_closure.trans hVU)) u),
    ae_restrict_mem V.isOpen.measurableSet] with x h1 h2 hx
  rw [h1, h2, representative_restrict _ _ hx,
    BoundedHolomorphicFunctions.extend_apply _ ⟨x, hx⟩, restrictBounded_apply]

/-- Bergman restriction is compact for proper, in particular finite-dimensional, values. -/
theorem isCompactOperator_restrict [ProperSpace F]
    (hV : IsCompact (closure (V : Set ℂ))) (hVU : closure (V : Set ℂ) ⊆ U) :
    IsCompactOperator
      (restrict (F := F) (SetLike.coe_subset_coe.mp (subset_closure.trans hVU))) := by
  let : IsFiniteMeasure (volume.restrict (V : Set ℂ)) :=
    isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hV.measure_lt_top).ne
  rw [← ofBounded_comp_restrictBounded hV hVU]
  exact (isCompactOperator_restrictBounded (F := F) hV hVU).clm_comp ofBounded

/-! ### Componentwise restriction of families of Bergman classes -/

section Pi

omit [CompleteSpace F]

variable {ι : Type*} {U V : ι → Opens ℂ}

/-- Componentwise restriction of a family of Bergman classes to smaller open sets. -/
def restrictPi (h : ∀ i, V i ≤ U i) :
    ((i : ι) → bergmanSpace F (U i)) →L[ℂ] ((i : ι) → bergmanSpace F (V i)) :=
  ContinuousLinearMap.piMap fun i ↦ restrict (h i)

@[simp]
theorem restrictPi_apply (h : ∀ i, V i ≤ U i) (u : (i : ι) → bergmanSpace F (U i)) (i : ι) :
    restrictPi h u i = restrict (h i) (u i) := (rfl)

/-- Relatively compact componentwise shrinking of a finite family gives a compact restriction,
for proper values. -/
theorem isCompactOperator_restrictPi [Finite ι] [ProperSpace F]
    (hV : ∀ i, IsCompact (closure (V i : Set ℂ))) (hVU : ∀ i, closure (V i : Set ℂ) ⊆ U i) :
    IsCompactOperator (restrictPi (F := F) fun i ↦ subset_closure.trans (hVU i)) := by
  apply IsCompactOperator.pi
  intro i
  exact (isCompactOperator_restrict (F := F) (hV i) (hVU i)).comp_clm
    (ContinuousLinearMap.proj (φ := fun i ↦ bergmanSpace F (U i)) i)

end Pi

section Pi₂

omit [CompleteSpace F]

variable {ι κ : Type*} {U V : ι → κ → Opens ℂ}

/-- Componentwise restriction of a doubly indexed family of Bergman classes to smaller open
sets. -/
def restrictPi₂ (h : ∀ i j, V i j ≤ U i j) :
    ((i : ι) → (j : κ) → bergmanSpace F (U i j)) →L[ℂ]
      ((i : ι) → (j : κ) → bergmanSpace F (V i j)) :=
  ContinuousLinearMap.piMap fun i ↦ restrictPi (h i)

@[simp]
theorem restrictPi₂_apply (h : ∀ i j, V i j ≤ U i j)
    (u : (i : ι) → (j : κ) → bergmanSpace F (U i j)) (i : ι) (j : κ) :
    restrictPi₂ h u i j = restrict (h i j) (u i j) := (rfl)

/-- Relatively compact componentwise shrinking of a finite doubly indexed family gives a compact
restriction, for proper values. -/
theorem isCompactOperator_restrictPi₂ [Finite ι] [Finite κ] [ProperSpace F]
    (hV : ∀ i j, IsCompact (closure (V i j : Set ℂ)))
    (hVU : ∀ i j, closure (V i j : Set ℂ) ⊆ U i j) :
    IsCompactOperator (restrictPi₂ (F := F) fun i j ↦ subset_closure.trans (hVU i j)) := by
  apply IsCompactOperator.pi
  intro i
  exact (isCompactOperator_restrictPi (F := F) (hV i) (hVU i)).comp_clm
    (ContinuousLinearMap.proj (φ := fun i ↦ (j : κ) → bergmanSpace F (U i j)) i)

end Pi₂

end AWC.Bergman
